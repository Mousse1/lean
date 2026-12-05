module

public import PhaseSpace.Ch26_FreeFlowFluctuations
public import PhaseSpace.Ch25_QuantumHistoryEquivalence

/-!
# 第二十七章　保存的散乱と間接測定による逆推定

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
実行：lake build +PhaseSpace.Ch27_ConservativeScatteringInference

目的：保存的な相互作用から、散乱粒子の読出しによる対象の共役量の
条件付き推定へ接続する。Ch26 の有限分布・平均・分散を再利用する。

入力と限定：
* 散乱行列の内積保存、全共役量・質量殻に関する選択則は入力。
  実際の局所散乱振幅、散乱率、装置の較正を導出するものではない。
* 同時確率は、散乱後の両部分系の両立するモード読出し、または
  古典的な準備ラベルと後続の測定結果について構成する。
  非可換な観測量の同時値や、未測定の過去の量子状態は仮定しない。
* 固定全共役量 Q から散乱後の対象共役量を補完的に推定する。
  初期の相手の共役量が既知なら、対象の移動量も推定できる。
  初期の対象共役量そのものを一般に復元できるとは主張しない。
* 条件付き推定の分散減少は結果平均についての定理であり、
  非選択状態の分散減少や各結果での分散減少とは異なる。
* 位置・時間座標の逆推定には散乱と座標との対応がさらに必要。
  Ch28 の環境記録・コヒーレンスとの接続は後続課題。

既存章を変更しない。追加公理や未完成証明の代用は用いない。
末尾の #print axioms はローカル監査用であり、監査済みではない。
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 27.1　保存選択則と散乱による共役量の移動 -/

/-- 単一成分の共役量。三成分について個別に適用できる。 -/
theorem ch27_charge_transfer_balance (a0 b0 a1 b1 : ℝ)
    (h : a0 + b0 = a1 + b1) : a1 - a0 = -(b1 - b0) := by
  linarith

theorem ch27_vector_transfer_balance (a0 b0 a1 b1 : Vec3)
    (h : a0 + b0 = a1 + b1) : a1 - a0 = -(b1 - b0) := by
  funext k
  have hk := congrFun h k
  change a0 k + b0 k = a1 k + b1 k at hk
  change a1 k - a0 k = -(b1 k - b0 k)
  linarith

/-- 固定全量を持つ二体系の散乱後の量は互いに補完的。 -/
theorem ch27_charge_complement (a b Q : ℝ) (h : a + b = Q) : a = Q - b := by
  linarith

/-- 閉じた模型で相手の初期値が既知なら、移動量の誤差も読出し誤差に等しい。 -/
theorem ch27_transfer_read_error (a0 b0 a1 b1 r : ℝ)
    (h : a0 + b0 = a1 + b1) :
    (a1 - a0) - (b0 - r) = r - b1 := by
  linarith

/-- 選択則から、固定固有値に支持を持つ振幅の散乱後の支持を導く。
    q は全共役量の一成分、または質量殻制約の固有値でよい。 -/
theorem ch27_scattering_support {J : Type} [Fintype J]
    (q : J → ℝ) (Q : ℝ) (S : Ch2Matrix J) (u : TemporalAmplitude J)
    (hs : Ch5Selection q S) (hu : ∀ j, q j ≠ Q → u j = 0) :
    ∀ i, q i ≠ Q → ch5Apply S u i = 0 := by
  classical
  intro i hi
  unfold ch5Apply
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : q j = Q
  · have hij : q i ≠ q j := by simpa [hj] using hi
    rw [hs i j hij, zero_mul]
  · rw [hu j hj, mul_zero]

/-- 内積保存する散乱の出力は、規格化された Born 分布を与える。 -/
theorem ch27_scattering_normalized {J : Type} [Fintype J]
    (S : Ch2Matrix J) (u : TemporalAmplitude J)
    (hS : Ch5InnerPreserving (ch5Apply S)) (hu : IsNormalized u) :
    IsNormalized (ch5Apply S u) := by
  unfold IsNormalized at hu ⊢
  rw [ch5_innerPreserving_weight _ hS u, hu]

/-- 共役量選択則と質量殻選択則を同時に課した有限散乱。 -/
theorem ch27_conservative_scattering {J : Type} [Fintype J]
    (q C : J → ℝ) (Q : ℝ) (S : Ch2Matrix J) (u : TemporalAmplitude J)
    (hS : Ch5InnerPreserving (ch5Apply S)) (hq : Ch5Selection q S)
    (hC : Ch5Selection C S) (hu : IsNormalized u)
    (hqu : ∀ j, q j ≠ Q → u j = 0) (hCu : ∀ j, C j ≠ 0 → u j = 0) :
    IsNormalized (ch5Apply S u) ∧
    (∀ j, q j ≠ Q → ch5Apply S u j = 0) ∧
    (∀ j, C j ≠ 0 → ch5Apply S u j = 0) :=
  ⟨ch27_scattering_normalized S u hS hu,
    ch27_scattering_support q Q S u hq hqu,
    ch27_scattering_support C 0 S u hC hCu⟩

/-! ## 27.2　有限同時分布と間接測定の条件付き分布 -/

/-- i は対象の読出し又は準備ラベル、r は環境の測定結果。
    正規化は列方向の総和を先に取る規約。 -/
structure Ch27Joint (I R : Type) [Fintype I] [Fintype R] where
  weight : I → R → ℝ
  nonneg : ∀ i r, 0 ≤ weight i r
  total : (∑ r, ∑ i, weight i r) = 1

/-- 両立する二体系の積基底読出し。出力振幅には干渉を含む。 -/
def ch27BornJoint {I R : Type} [Fintype I] [Fintype R]
    (u : TemporalAmplitude (I × R)) (hu : IsNormalized u) : Ch27Joint I R where
  weight := fun i r => bornWeight u (i,r)
  nonneg := fun i r => bornWeight_nonneg u (i,r)
  total := by
    have h := (ch26BornDistribution u hu).total
    change (∑ p : I × R, bornWeight u p) = 1 at h
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_comm]
    exact h

/-- 散乱を先に作用させ、次に二体系の読出しを行う。 -/
def ch27ScatteredJoint {I R : Type} [Fintype I] [Fintype R]
    (S : Ch2Matrix (I × R)) (u : TemporalAmplitude (I × R))
    (hS : Ch5InnerPreserving (ch5Apply S)) (hu : IsNormalized u) : Ch27Joint I R :=
  ch27BornJoint (ch5Apply S u) (ch27_scattering_normalized S u hS hu)

theorem ch27_scattering_joint_probability {I R : Type} [Fintype I] [Fintype R]
    (S : Ch2Matrix (I × R)) (u : TemporalAmplitude (I × R))
    (hS : Ch5InnerPreserving (ch5Apply S)) (hu : IsNormalized u) (i : I) (r : R) :
    (ch27ScatteredJoint S u hS hu).weight i r = bornWeight (ch5Apply S u) (i,r) := rfl

/-- 古典的な準備ラベルに依存する読出しの確率核。
    各行の規格化は量子 instrument の完全性等から別途与える。 -/
def ch27KernelJoint {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (K : I → Ch26Distribution R) : Ch27Joint I R where
  weight := fun i r => w.weight i * (K i).weight r
  nonneg := fun i r => mul_nonneg (w.nonneg i) ((K i).nonneg r)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Ch26Distribution.total, mul_one]

def ch27RecordMass {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (r : R) : ℝ := ∑ i, J.weight i r

def ch27RecordDistribution {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) : Ch26Distribution R where
  weight := ch27RecordMass J
  nonneg := fun r => Finset.sum_nonneg (fun i _ => J.nonneg i r)
  total := J.total

def ch27TargetDistribution {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) : Ch26Distribution I where
  weight := fun i => ∑ r, J.weight i r
  nonneg := fun i => Finset.sum_nonneg (fun r _ => J.nonneg i r)
  total := by rw [Finset.sum_comm]; exact J.total

theorem ch27_record_nonneg {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (r : R) : 0 ≤ ch27RecordMass J r :=
  (ch27RecordDistribution J).nonneg r

theorem ch27_zero_column {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (r : R) (h : ch27RecordMass J r = 0) (i : I) :
    J.weight i r = 0 := by
  classical
  have hi : J.weight i r ≤ ch27RecordMass J r :=
    Finset.single_le_sum (fun j _ => J.nonneg j r) (Finset.mem_univ i)
  rw [h] at hi
  linarith [J.nonneg i r]

/-- 正の確率を持つ結果に限って規格化する。確率零の結果は除外。 -/
def ch27Posterior {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (r : R) (hr : 0 < ch27RecordMass J r) : Ch26Distribution I where
  weight := fun i => J.weight i r / ch27RecordMass J r
  nonneg := fun i => div_nonneg (J.nonneg i r) hr.le
  total := by
    rw [← Finset.sum_div]
    change ch27RecordMass J r / ch27RecordMass J r = 1
    exact div_self (ne_of_gt hr)

theorem ch27_bayes {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (K : I → Ch26Distribution R) (r : R)
    (hr : 0 < ch27RecordMass (ch27KernelJoint w K) r) (i : I) :
    (ch27Posterior (ch27KernelJoint w K) r hr).weight i =
      w.weight i * (K i).weight r / ch27RecordMass (ch27KernelJoint w K) r := rfl

/-! ## 27.3　条件付き平均・二乗誤差・全分散 -/

/-- 一列の非規格化一次モーメント。 -/
def ch27Moment {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) : ℝ := ∑ i, J.weight i r * f i

/-- 質量零の列には便宜上 0 を割り当てる。物理的な条件付き状態ではない。 -/
def ch27ConditionalMean {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) : ℝ :=
  ch27Moment J f r / ch27RecordMass J r

theorem ch27_conditional_mean_posterior {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) (hr : 0 < ch27RecordMass J r) :
    ch26Mean (ch27Posterior J r hr) f = ch27ConditionalMean J f r := by
  unfold ch26Mean ch27ConditionalMean ch27Moment
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change J.weight i r / ch27RecordMass J r * f i =
    J.weight i r * f i / ch27RecordMass J r
  ring

theorem ch27_mass_mul_mean {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) :
    ch27RecordMass J r * ch27ConditionalMean J f r = ch27Moment J f r := by
  by_cases h : ch27RecordMass J r = 0
  · have hm : ch27Moment J f r = 0 := by
      unfold ch27Moment
      simp [ch27_zero_column J r h]
    simp [h, hm]
  · unfold ch27ConditionalMean
    field_simp [h] <;> ring

/-- 任意の推定値 a に対する、結果 r の重み込み二乗誤差。 -/
def ch27ColumnRisk {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) (a : ℝ) : ℝ :=
  ∑ i, J.weight i r * (f i-a)^2

theorem ch27_column_risk_nonneg {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) (a : ℝ) :
    0 ≤ ch27ColumnRisk J f r a := by
  unfold ch27ColumnRisk
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (J.nonneg i r) (sq_nonneg _))

/-- 条件付き平均の周りの非規格化一次モーメントは零。 -/
theorem ch27_centered_column_zero {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) :
    (∑ i, J.weight i r * (f i - ch27ConditionalMean J f r)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change ch27Moment J f r - ch27RecordMass J r * ch27ConditionalMean J f r = 0
  rw [ch27_mass_mul_mean, sub_self]

/-- 二乗誤差の直交分解。条件付き平均が最良の二乗誤差推定量である理由。 -/
theorem ch27_column_risk_decomposition {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) (a : ℝ) :
    ch27ColumnRisk J f r a =
      ch27ColumnRisk J f r (ch27ConditionalMean J f r) +
      ch27RecordMass J r * (ch27ConditionalMean J f r-a)^2 := by
  let m := ch27ConditionalMean J f r
  change (∑ i, J.weight i r * (f i-a)^2) =
    (∑ i, J.weight i r * (f i-m)^2) + ch27RecordMass J r * (m-a)^2
  calc
    _ = ∑ i, (J.weight i r * (f i-m)^2 +
          (J.weight i r * (f i-m)) * (2*(m-a)) + J.weight i r * (m-a)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hz : (∑ i, J.weight i r * (f i-m)) = 0 := ch27_centered_column_zero J f r
      rw [hz, zero_mul, add_zero] <;> rfl

theorem ch27_conditional_mean_optimal {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) (a : ℝ) :
    ch27ColumnRisk J f r (ch27ConditionalMean J f r) ≤ ch27ColumnRisk J f r a := by
  rw [ch27_column_risk_decomposition J f r a]
  have h := mul_nonneg (ch27_record_nonneg J r)
    (sq_nonneg (ch27ConditionalMean J f r-a))
  linarith

/-- 各列の非規格化分散の和。確率零の結果は自動的に寄与しない。 -/
def ch27ExpectedPosteriorVar {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) : ℝ :=
  ∑ r, ch27ColumnRisk J f r (ch27ConditionalMean J f r)

theorem ch27_column_posterior_variance {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (r : R) (hr : 0 < ch27RecordMass J r) :
    ch27ColumnRisk J f r (ch27ConditionalMean J f r) =
      ch27RecordMass J r * ch26Var (ch27Posterior J r hr) f := by
  have hm := ch27_conditional_mean_posterior J f r hr
  change (∑ i, J.weight i r * (f i-ch27ConditionalMean J f r)^2) =
    ch27RecordMass J r * (∑ i, (J.weight i r / ch27RecordMass J r) *
      (f i-ch26Mean (ch27Posterior J r hr) f)^2)
  rw [hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt hr] <;> ring

/-- 全期待値の公式。 -/
theorem ch27_total_mean {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) :
    ch26Mean (ch27RecordDistribution J) (ch27ConditionalMean J f) =
      ch26Mean (ch27TargetDistribution J) f := by
  change (∑ r, ch27RecordMass J r * ch27ConditionalMean J f r) =
    ∑ i, (∑ r, J.weight i r) * f i
  simp only [ch27_mass_mul_mean, ch27Moment, Finset.sum_mul]
  exact Finset.sum_comm

/-- 全分散の公式：観測前の（対象周辺）分散 = 平均事後分散 + 条件付き平均の分散。
    「観測前」はここでは同時分布の記録をまだ読まない段階であり、散乱前ではない。 -/
theorem ch27_total_variance {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) :
    ch26Var (ch27TargetDistribution J) f =
      ch27ExpectedPosteriorVar J f +
        ch26Var (ch27RecordDistribution J) (ch27ConditionalMean J f) := by
  let a := ch26Mean (ch27TargetDistribution J) f
  have h1 : ch26Var (ch27TargetDistribution J) f = ∑ r, ch27ColumnRisk J f r a := by
    change (∑ i, (∑ r, J.weight i r) * (f i-a)^2) =
      ∑ r, ∑ i, J.weight i r * (f i-a)^2
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  calc
    _ = ∑ r, ch27ColumnRisk J f r a := h1
    _ = ∑ r, (ch27ColumnRisk J f r (ch27ConditionalMean J f r) +
          ch27RecordMass J r * (ch27ConditionalMean J f r-a)^2) := by
      apply Finset.sum_congr rfl
      intro r _
      exact ch27_column_risk_decomposition J f r a
    _ = _ := by
      rw [Finset.sum_add_distrib]
      change ch27ExpectedPosteriorVar J f +
        (∑ r, ch27RecordMass J r * (ch27ConditionalMean J f r-a)^2) =
        ch27ExpectedPosteriorVar J f +
          (∑ r, ch27RecordMass J r * (ch27ConditionalMean J f r-
            ch26Mean (ch27RecordDistribution J) (ch27ConditionalMean J f))^2)
      rw [ch27_total_mean] <;> rfl

theorem ch27_expected_uncertainty_reduction {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) :
    ch27ExpectedPosteriorVar J f ≤ ch26Var (ch27TargetDistribution J) f := by
  rw [ch27_total_variance]
  have h := ch26_var_nonneg (ch27RecordDistribution J) (ch27ConditionalMean J f)
  linarith

/-- 記録から任意に推定するより、条件付き平均の平均二乗誤差は小さい。 -/
theorem ch27_mean_square_optimal {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (g : R → ℝ) :
    ch27ExpectedPosteriorVar J f ≤ ∑ r, ch27ColumnRisk J f r (g r) := by
  unfold ch27ExpectedPosteriorVar
  exact Finset.sum_le_sum (fun r _ => ch27_conditional_mean_optimal J f r (g r))

/-! ## 27.4　固定全共役量と読出し精度 -/

/-- 許容支持上で固定全量を要求する。確率零のチャネルは制限しない。 -/
def Ch27FixedTotal {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (a : I → ℝ) (b : R → ℝ) (Q : ℝ) : Prop :=
  ∀ i r, J.weight i r ≠ 0 → a i + b r = Q

/-- 散乱後の全量支持から、Born 同時分布の固定全量性を導く。 -/
theorem ch27_born_fixed_total {I R : Type} [Fintype I] [Fintype R]
    (u : TemporalAmplitude (I × R)) (hu : IsNormalized u)
    (a : I → ℝ) (b : R → ℝ) (Q : ℝ)
    (hs : ∀ j : I × R, a j.1 + b j.2 ≠ Q → u j = 0) :
    Ch27FixedTotal (ch27BornJoint u hu) a b Q := by
  intro i r hw
  by_contra hn
  have hz := hs (i,r) hn
  apply hw
  change bornWeight u (i,r) = 0
  simp [bornWeight, hz]

/-- 既存選択則から散乱後の全量補完を具体的に接続する。 -/
theorem ch27_scattered_fixed_total {I R : Type} [Fintype I] [Fintype R]
    (S : Ch2Matrix (I × R)) (u : TemporalAmplitude (I × R))
    (hS : Ch5InnerPreserving (ch5Apply S)) (hu : IsNormalized u)
    (a : I → ℝ) (b : R → ℝ) (Q : ℝ)
    (hs : Ch5Selection (fun j : I × R => a j.1 + b j.2) S)
    (h0 : ∀ j : I × R, a j.1 + b j.2 ≠ Q → u j = 0) :
    Ch27FixedTotal (ch27ScatteredJoint S u hS hu) a b Q :=
  ch27_born_fixed_total _ (ch27_scattering_normalized S u hS hu) a b Q
    (ch27_scattering_support (fun j : I × R => a j.1 + b j.2) Q S u hs h0)

/-- 正確な相手の共役量読出しでは対象の補完推定の誤差が零。 -/
theorem ch27_exact_charge_risk {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (a : I → ℝ) (b : R → ℝ) (Q : ℝ)
    (h : Ch27FixedTotal J a b Q) (r : R) :
    ch27ColumnRisk J a r (Q-b r) = 0 := by
  unfold ch27ColumnRisk
  apply Finset.sum_eq_zero
  intro i _
  by_cases hw : J.weight i r = 0
  · simp [hw]
  · have he := ch27_charge_complement (a i) (b r) Q (h i r hw)
    simp [he]

/-- 確率が正の結果について、対象の条件付き平均を保存則から逆算する。 -/
theorem ch27_conditional_charge {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (a : I → ℝ) (b : R → ℝ) (Q : ℝ)
    (h : Ch27FixedTotal J a b Q) (r : R) (hr : 0 < ch27RecordMass J r) :
    ch27ConditionalMean J a r = Q-b r := by
  have hm : ch27Moment J a r = ch27RecordMass J r * (Q-b r) := by
    unfold ch27Moment ch27RecordMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw : J.weight i r = 0
    · simp [hw]
    · rw [ch27_charge_complement (a i) (b r) Q (h i r hw)]
  have he := ch27_mass_mul_mean J a r
  rw [hm] at he
  exact mul_left_cancel₀ (ne_of_gt hr) he

theorem ch27_exact_posterior_variance {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (a : I → ℝ) (b : R → ℝ) (Q : ℝ)
    (h : Ch27FixedTotal J a b Q) : ch27ExpectedPosteriorVar J a = 0 := by
  unfold ch27ExpectedPosteriorVar
  apply Finset.sum_eq_zero
  intro r _
  have hle := ch27_conditional_mean_optimal J a r (Q-b r)
  rw [ch27_exact_charge_risk J a b Q h r] at hle
  exact le_antisymm hle (ch27_column_risk_nonneg J a r _)

/-- 有限精度読出しの十分条件。b̂ は相手の共役量の推定値。
    保存則と較正誤差 ε の仮定から、補完推定の条件付き二乗誤差を制限する。 -/
theorem ch27_calibrated_risk_bound {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (a : I → ℝ) (bhat : R → ℝ) (Q ε : ℝ)
    (hε : 0 ≤ ε)
    (h : ∀ i r, J.weight i r ≠ 0 → |a i + bhat r-Q| ≤ ε) (r : R) :
    ch27ColumnRisk J a r (Q-bhat r) ≤ ch27RecordMass J r * ε^2 := by
  unfold ch27ColumnRisk ch27RecordMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hw : J.weight i r = 0
  · simp [hw]
  · have hab := abs_le.mp (h i r hw)
    have hlow : -ε ≤ a i-(Q-bhat r) := by linarith [hab.1]
    have hhigh : a i-(Q-bhat r) ≤ ε := by linarith [hab.2]
    have hprod := mul_nonneg (sub_nonneg.mpr hhigh) (by linarith : 0 ≤ ε+(a i-(Q-bhat r)))
    apply mul_le_mul_of_nonneg_left _ (J.nonneg i r)
    nlinarith only [hprod]

theorem ch27_calibrated_expected_variance_bound {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (a : I → ℝ) (bhat : R → ℝ) (Q ε : ℝ)
    (hε : 0 ≤ ε)
    (h : ∀ i r, J.weight i r ≠ 0 → |a i + bhat r-Q| ≤ ε) :
    ch27ExpectedPosteriorVar J a ≤ ε^2 := by
  calc
    _ ≤ ∑ r, ch27ColumnRisk J a r (Q-bhat r) := ch27_mean_square_optimal J a _
    _ ≤ ∑ r, ch27RecordMass J r * ε^2 :=
      Finset.sum_le_sum (fun r _ => ch27_calibrated_risk_bound J a bhat Q ε hε h r)
    _ = ε^2 := by rw [← Finset.sum_mul]; change (∑ r, ∑ i, J.weight i r)*ε^2 = _; rw [J.total, one_mul]

/-! ## 27.5　保存則のみでは座標や過去の状態は同定されない -/

/-- 準備によらず同じ記録分布を与える核。相互作用が座標情報を運ぶとは限らない。 -/
def ch27BlindJoint {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (v : Ch26Distribution R) : Ch27Joint I R :=
  ch27KernelJoint w (fun _ => v)

theorem ch27_blind_record {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (v : Ch26Distribution R) (r : R) :
    ch27RecordMass (ch27BlindJoint w v) r = v.weight r := by
  change (∑ i, w.weight i * v.weight r) = v.weight r
  rw [← Finset.sum_mul, w.total, one_mul]

theorem ch27_blind_posterior {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (v : Ch26Distribution R) (r : R)
    (hr : 0 < ch27RecordMass (ch27BlindJoint w v) r) (i : I) :
    (ch27Posterior (ch27BlindJoint w v) r hr).weight i = w.weight i := by
  change w.weight i * v.weight r / ch27RecordMass (ch27BlindJoint w v) r = w.weight i
  rw [ch27_blind_record] at hr ⊢
  field_simp [ne_of_gt hr] <;> ring

/-- 同じ固定全共役量でも、全準備について同じ記録統計となり得る。
    a,b が縮退していれば位置等の異なるラベルを保存則だけで識別できない。 -/
theorem ch27_conservation_alone_insufficient {I R : Type} [Fintype I] [Fintype R]
    (w w' : Ch26Distribution I) (v : Ch26Distribution R) (A B : ℝ) :
    Ch27FixedTotal (ch27BlindJoint w v) (fun _ => A) (fun _ => B) (A+B) ∧
    Ch27FixedTotal (ch27BlindJoint w' v) (fun _ => A) (fun _ => B) (A+B) ∧
    (∀ r, ch27RecordMass (ch27BlindJoint w v) r =
      ch27RecordMass (ch27BlindJoint w' v) r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i r h; rfl
  · intro i r h; rfl
  · intro r; rw [ch27_blind_record, ch27_blind_record]

/-- 二つの異なる対象値を含む等確率準備。 -/
def ch27Fair : Ch26Distribution (Fin 2) where
  weight := fun _ => 1/2
  nonneg := by intro i; norm_num
  total := by norm_num [Fin.sum_univ_two]

def ch27BinaryValue (i : Fin 2) : ℝ := if i = 0 then 0 else 1

theorem ch27_blind_example_nontrivial :
    ch26Var ch27Fair ch27BinaryValue = 1/4 ∧
    (∀ r : Fin 2, ch27RecordMass (ch27BlindJoint ch27Fair ch27Fair) r = 1/2) := by
  constructor
  · norm_num [ch26Var, ch26Mean, ch26Center, ch27Fair, ch27BinaryValue, Fin.sum_univ_two]
  · intro r; rw [ch27_blind_record] <;> rfl

/-- 二チャネルの完全な補完記録。全量 1 の二つのチャネルに等確率を置く。
    この同時分布自体は具体的な散乱 Hamiltonian の導出ではない。 -/
def ch27ComplementaryBinary : Ch27Joint (Fin 2) (Fin 2) where
  weight := fun i r => if i = r then 0 else 1/2
  nonneg := by
    intro i r
    split <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

theorem ch27_binary_fixed_total :
    Ch27FixedTotal ch27ComplementaryBinary ch27BinaryValue ch27BinaryValue 1 := by
  intro i r h
  fin_cases i <;> fin_cases r
  all_goals
    norm_num [ch27ComplementaryBinary] at h <;>
      norm_num [ch27BinaryValue]

theorem ch27_binary_exact_inference :
    ch27ExpectedPosteriorVar ch27ComplementaryBinary ch27BinaryValue = 0 :=
  ch27_exact_posterior_variance _ _ _ 1 ch27_binary_fixed_total

/-- 同じ対象周辺分布でも、記録が無情報なら事後分散は残る。 -/
theorem ch27_blind_binary_retains_variance :
    ch27ExpectedPosteriorVar (ch27BlindJoint ch27Fair ch27Fair) ch27BinaryValue = 1/4 := by
  unfold ch27ExpectedPosteriorVar ch27ColumnRisk ch27ConditionalMean ch27Moment
  simp [ch27BlindJoint, ch27KernelJoint, ch27RecordMass, ch27Fair,
    ch27BinaryValue, Fin.sum_univ_two] <;> norm_num

/-! ## 27.6　統合証明と監査 -/

/-- 同一の散乱出力について、固定全量、正確な間接読出し、全分散を接続。
    これは対象の共役量の結果平均についての証明であり、一般の位置測定ではない。 -/
theorem ch27_scattering_inference_certificate {I R : Type} [Fintype I] [Fintype R]
    (S : Ch2Matrix (I × R)) (u : TemporalAmplitude (I × R))
    (hS : Ch5InnerPreserving (ch5Apply S)) (hu : IsNormalized u)
    (a : I → ℝ) (b : R → ℝ) (Q : ℝ)
    (hs : Ch5Selection (fun j : I × R => a j.1 + b j.2) S)
    (h0 : ∀ j : I × R, a j.1 + b j.2 ≠ Q → u j = 0) :
    let J := ch27ScatteredJoint S u hS hu
    Ch27FixedTotal J a b Q ∧ ch27ExpectedPosteriorVar J a = 0 ∧
      ch26Var (ch27TargetDistribution J) a =
        ch26Var (ch27RecordDistribution J) (ch27ConditionalMean J a) := by
  dsimp only
  have h := ch27_scattered_fixed_total S u hS hu a b Q hs h0
  have hz := ch27_exact_posterior_variance _ a b Q h
  refine ⟨h, hz, ?_⟩
  rw [ch27_total_variance, hz, zero_add]

#print axioms ch27_conservative_scattering
#print axioms ch27_scattering_joint_probability
#print axioms ch27_bayes
#print axioms ch27_column_posterior_variance
#print axioms ch27_total_variance
#print axioms ch27_expected_uncertainty_reduction
#print axioms ch27_scattered_fixed_total
#print axioms ch27_calibrated_expected_variance_bound
#print axioms ch27_conservation_alone_insufficient
#print axioms ch27_binary_exact_inference
#print axioms ch27_blind_binary_retains_variance
#print axioms ch27_scattering_inference_certificate

end TemporalReconstruction
