module

public import PhaseSpace.Ch20_PrequantizationPhaseBridge

/-!
# 第二十六章　自由制約流における平均・揺らぎ・質量依存性

Lean 4.37.0-rc1 / 対応 Mathlib を想定（Ch20 と同じ）。実コンパイル未確認。
実行：lake build +PhaseSpace.Ch26_FreeFlowFluctuations

入力と範囲：
* Ch20 の自由制約流をそのまま使用する。流のパラメータ s は物理時計ではない。
* 有限の初期チャネルに非負・総和1の重みを与え、自由流ではその重みを保持する。
  古典的な有限分布、または指定されたモード基底の Born 重みとして使用できる。
  非可換な時間・位置演算子の同時確率分布の存在は仮定も主張もしない。
* 平均、中心化、共分散、分散を定義し、線形自由流に沿う二次式を導く。
  個々の自由チャネルの共役量の保存と質量殻の保存を継承する。
* 正の時計射影を選んだ場合の時計較正をチャネルごとに構成する。
  共通の射影速度を持つ族について、固定時計読みにおける空間分散を導く。
* 質量抑制は条件付きである。μ は Ch20 の質量パラメータ（エネルギーの次元）。
  μ = m c² と同定する場合に通常の質量 m を得る。共通射影速度 e ≥ μ、
  同じ初期分散・運動量分散、初期共分散零等の条件を明示する。
* 非零平均の進行、有限分布の逆行確率上限、同じ揺らぎを保持した反復を検査。
  相互作用・デコヒーレンス・量子時計 POVM・連続波束の導出は後続章の課題。

既存章への変更なし。追加公理、sorry、admit を用いない方針。
以下の #print axioms はローカルでの監査用であり、監査済みという意味ではない。
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 26.1　有限分布と期待値 -/

structure Ch26Distribution (I : Type) [Fintype I] where
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : (∑ i, weight i) = 1

/-- モード読出しの確率に限定した Born 重み。位相・干渉の情報はこの分布にない。 -/
def ch26BornDistribution {I : Type} [Fintype I]
    (u : TemporalAmplitude I) (hu : IsNormalized u) : Ch26Distribution I where
  weight := bornWeight u
  nonneg := bornWeight_nonneg u
  total := by
    change totalWeight u = 1 at hu
    simpa [totalWeight] using hu

def ch26Mean {I : Type} [Fintype I] (w : Ch26Distribution I) (f : I → ℝ) : ℝ :=
  ∑ i, w.weight i * f i

theorem ch26_mean_congr {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f g : I → ℝ) (h : ∀ i, f i = g i) : ch26Mean w f = ch26Mean w g := by
  have he : f = g := funext h
  rw [he]

theorem ch26_mean_const {I : Type} [Fintype I] (w : Ch26Distribution I) (a : ℝ) :
    ch26Mean w (fun _ => a) = a := by
  unfold ch26Mean
  rw [← Finset.sum_mul, w.total, one_mul]

theorem ch26_mean_add {I : Type} [Fintype I] (w : Ch26Distribution I) (f g : I → ℝ) :
    ch26Mean w (fun i => f i + g i) = ch26Mean w f + ch26Mean w g := by
  simp only [ch26Mean, mul_add, Finset.sum_add_distrib]

theorem ch26_mean_scale {I : Type} [Fintype I] (w : Ch26Distribution I)
    (a : ℝ) (f : I → ℝ) : ch26Mean w (fun i => a * f i) = a * ch26Mean w f := by
  unfold ch26Mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ch26_mean_mono {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f g : I → ℝ) (h : ∀ i, f i ≤ g i) : ch26Mean w f ≤ ch26Mean w g := by
  unfold ch26Mean
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i))

def ch26Center {I : Type} [Fintype I] (w : Ch26Distribution I) (f : I → ℝ) (i : I) : ℝ :=
  f i - ch26Mean w f

theorem ch26_center_mean_zero {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f : I → ℝ) : ch26Mean w (ch26Center w f) = 0 := by
  unfold ch26Center ch26Mean
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, one_mul, sub_self]

/-- 一般の一次発展 f+s v。 -/
def ch26Affine {I : Type} (f v : I → ℝ) (s : ℝ) (i : I) : ℝ := f i + s * v i

theorem ch26_flow_mean {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f v : I → ℝ) (s : ℝ) :
    ch26Mean w (ch26Affine f v s) = ch26Mean w f + s * ch26Mean w v := by
  unfold ch26Affine
  rw [ch26_mean_add, ch26_mean_scale]

theorem ch26_fluctuation_decomposition {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f v : I → ℝ) (s : ℝ) (i : I) :
    ch26Affine f v s i = ch26Mean w f + s * ch26Mean w v +
      (ch26Center w f i + s * ch26Center w v i) := by
  unfold ch26Affine ch26Center
  ring

theorem ch26_center_affine {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f v : I → ℝ) (s : ℝ) (i : I) :
    ch26Center w (ch26Affine f v s) i = ch26Center w f i + s * ch26Center w v i := by
  unfold ch26Center
  rw [ch26_flow_mean]
  unfold ch26Affine
  ring

/-! ## 26.2　共分散と分散の厳密な発展 -/

def ch26Cov {I : Type} [Fintype I] (w : Ch26Distribution I) (f g : I → ℝ) : ℝ :=
  ch26Mean w (fun i => ch26Center w f i * ch26Center w g i)

def ch26Var {I : Type} [Fintype I] (w : Ch26Distribution I) (f : I → ℝ) : ℝ :=
  ch26Mean w (fun i => (ch26Center w f i)^2)

theorem ch26_var_nonneg {I : Type} [Fintype I] (w : Ch26Distribution I) (f : I → ℝ) :
    0 ≤ ch26Var w f := by
  unfold ch26Var ch26Mean
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) (sq_nonneg _))

theorem ch26_cov_comm {I : Type} [Fintype I] (w : Ch26Distribution I) (f g : I → ℝ) :
    ch26Cov w f g = ch26Cov w g f := by
  unfold ch26Cov
  apply ch26_mean_congr
  intro i
  ring

theorem ch26_cov_self {I : Type} [Fintype I] (w : Ch26Distribution I) (f : I → ℝ) :
    ch26Cov w f f = ch26Var w f := by
  unfold ch26Cov ch26Var
  apply ch26_mean_congr
  intro i
  ring

theorem ch26_flow_covariance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f v g u : I → ℝ) (s t : ℝ) :
    ch26Cov w (ch26Affine f v s) (ch26Affine g u t) =
      ch26Cov w f g + t * ch26Cov w f u + s * ch26Cov w v g +
        (s*t) * ch26Cov w v u := by
  unfold ch26Cov
  have he : (fun i => ch26Center w (ch26Affine f v s) i *
      ch26Center w (ch26Affine g u t) i) =
      (fun i => ch26Center w f i * ch26Center w g i +
        t * (ch26Center w f i * ch26Center w u i) +
        s * (ch26Center w v i * ch26Center w g i) +
        (s*t) * (ch26Center w v i * ch26Center w u i)) := by
    funext i
    rw [ch26_center_affine, ch26_center_affine]
    ring
  rw [he]
  simp only [ch26_mean_add, ch26_mean_scale]

theorem ch26_flow_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f v : I → ℝ) (s : ℝ) :
    ch26Var w (ch26Affine f v s) = ch26Var w f + 2*s*ch26Cov w f v +
      s^2*ch26Var w v := by
  rw [← ch26_cov_self w (ch26Affine f v s), ch26_flow_covariance,
    ch26_cov_comm w v f, ch26_cov_self, ch26_cov_self]
  ring

theorem ch26_var_scale {I : Type} [Fintype I] (w : Ch26Distribution I)
    (a : ℝ) (f : I → ℝ) : ch26Var w (fun i => a*f i) = a^2 * ch26Var w f := by
  unfold ch26Var
  have he : (fun i => (ch26Center w (fun j => a*f j) i)^2) =
      (fun i => a^2 * (ch26Center w f i)^2) := by
    funext i
    unfold ch26Center
    rw [ch26_mean_scale]
    ring
  rw [he, ch26_mean_scale]

/-! ## 26.3　Ch20 の自由制約流との接続 -/

def ch26Flow {I : Type} (b : ModelParameters) (z : I → PhasePoint) (s : ℝ) : I → PhasePoint :=
  fun i => ch20ConstraintFlow b s (z i)

def ch26ClockRead (n : Vec3) (z : PhasePoint) : ℝ := dot3 n z.1.2

def ch26ClockRate (n : Vec3) (z : PhasePoint) : ℝ := dot3 n (temporalEnergy z)

def ch26SpaceRead (a : Vec3) (z : PhasePoint) : ℝ := dot3 a z.1.1

def ch26SpaceRate (b : ModelParameters) (a : Vec3) (z : PhasePoint) : ℝ :=
  b.lightSpeed^2 * dot3 a z.2.1

theorem ch26_flow_charges (b : ModelParameters) (z : PhasePoint) (s : ℝ) :
    (ch20ConstraintFlow b s z).2 = z.2 := rfl

theorem ch26_flow_energy (b : ModelParameters) (z : PhasePoint) (s : ℝ) :
    temporalEnergy (ch20ConstraintFlow b s z) = temporalEnergy z := rfl

theorem ch26_flow_shell {I : Type} (b : ModelParameters) (z : I → PhasePoint) (s : ℝ)
    (h : ∀ i, phasePointOnShell b (z i)) : ∀ i, phasePointOnShell b (ch26Flow b z s i) := by
  intro i
  exact ch20_flow_shell b s (z i) (h i)

theorem ch26_clock_read_flow (b : ModelParameters) (n : Vec3) (z : PhasePoint) (s : ℝ) :
    ch26ClockRead n (ch20ConstraintFlow b s z) = ch26ClockRead n z + s*ch26ClockRate n z := by
  change dot3 n (z.1.2+s • (-z.2.2)) = dot3 n z.1.2 + s*dot3 n (temporalEnergy z)
  rw [dot3_add_right, dot3_smul_right] <;> rfl

theorem ch26_space_read_flow (b : ModelParameters) (a : Vec3) (z : PhasePoint) (s : ℝ) :
    ch26SpaceRead a (ch20ConstraintFlow b s z) = ch26SpaceRead a z + s*ch26SpaceRate b a z := by
  change dot3 a (z.1.1+s • (b.lightSpeed^2 • z.2.1)) =
    dot3 a z.1.1 + s*(b.lightSpeed^2*dot3 a z.2.1)
  rw [dot3_add_right, dot3_smul_right, dot3_smul_right]

theorem ch26_clock_affine {I : Type} (b : ModelParameters) (n : Vec3)
    (z : I → PhasePoint) (s : ℝ) :
    (fun i => ch26ClockRead n (ch26Flow b z s i)) =
      ch26Affine (fun i => ch26ClockRead n (z i)) (fun i => ch26ClockRate n (z i)) s := by
  funext i
  exact ch26_clock_read_flow b n (z i) s

theorem ch26_space_affine {I : Type} (b : ModelParameters) (a : Vec3)
    (z : I → PhasePoint) (s : ℝ) :
    (fun i => ch26SpaceRead a (ch26Flow b z s i)) =
      ch26Affine (fun i => ch26SpaceRead a (z i)) (fun i => ch26SpaceRate b a (z i)) s := by
  funext i
  exact ch26_space_read_flow b a (z i) s

/-- 任意の方向への射影について成立。三成分の平均は次のベクトル定理で扱う。 -/
theorem ch26_clock_mean {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n : Vec3) (z : I → PhasePoint) (s : ℝ) :
    ch26Mean w (fun i => ch26ClockRead n (ch26Flow b z s i)) =
      ch26Mean w (fun i => ch26ClockRead n (z i)) +
      s * ch26Mean w (fun i => ch26ClockRate n (z i)) := by
  rw [ch26_clock_affine, ch26_flow_mean]

theorem ch26_clock_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n : Vec3) (z : I → PhasePoint) (s : ℝ) :
    ch26Var w (fun i => ch26ClockRead n (ch26Flow b z s i)) =
      ch26Var w (fun i => ch26ClockRead n (z i)) +
      2*s*ch26Cov w (fun i => ch26ClockRead n (z i)) (fun i => ch26ClockRate n (z i)) +
      s^2*ch26Var w (fun i => ch26ClockRate n (z i)) := by
  rw [ch26_clock_affine, ch26_flow_variance]

theorem ch26_space_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (a : Vec3) (z : I → PhasePoint) (s : ℝ) :
    ch26Var w (fun i => ch26SpaceRead a (ch26Flow b z s i)) =
      ch26Var w (fun i => ch26SpaceRead a (z i)) +
      2*s*ch26Cov w (fun i => ch26SpaceRead a (z i)) (fun i => ch26SpaceRate b a (z i)) +
      s^2*ch26Var w (fun i => ch26SpaceRate b a (z i)) := by
  rw [ch26_space_affine, ch26_flow_variance]

def ch26VectorMean {I : Type} [Fintype I] (w : Ch26Distribution I) (f : I → Vec3) : Vec3 :=
  fun k => ch26Mean w (fun i => f i k)

theorem ch26_temporal_vector_mean {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (z : I → PhasePoint) (s : ℝ) :
    ch26VectorMean w (fun i => (ch26Flow b z s i).1.2) =
      ch26VectorMean w (fun i => (z i).1.2) +
        s • ch26VectorMean w (fun i => temporalEnergy (z i)) := by
  funext k
  change ch26Mean w (fun i => ((z i).1.2+s • (-(z i).2.2)) k) = _
  simp only [ch26VectorMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ch26_flow_mean w (fun i => (z i).1.2 k) (fun i => temporalEnergy (z i) k) s

theorem ch26_energy_vector_mean_preserved {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (z : I → PhasePoint) (s : ℝ) :
    ch26VectorMean w (fun i => temporalEnergy (ch26Flow b z s i)) =
      ch26VectorMean w (fun i => temporalEnergy (z i)) := rfl

/-! ## 26.4　統計的時計：正の平均、持続する揺らぎ、逆行確率 -/

theorem ch26_clock_mean_strictMono {I : Type} [Fintype I]
    (w : Ch26Distribution I)
    (b : ModelParameters) (n : Vec3) (z : I → PhasePoint)
    (h : 0 < ch26Mean w (fun i => ch26ClockRate n (z i))) :
    StrictMono (fun s : ℝ =>
      ch26Mean w (fun i => ch26ClockRead n (ch26Flow b z s i))) := by
  intro s t hst
  change
    ch26Mean w (fun i => ch26ClockRead n (ch26Flow b z s i)) <
    ch26Mean w (fun i => ch26ClockRead n (ch26Flow b z t i))
  rw [ch26_clock_mean w b n z s,
      ch26_clock_mean w b n z t]
  have hp := mul_lt_mul_of_pos_right hst h
  linarith only [hp]

/-- 同一の共役量を N 回保持する比較模型。独立反復ではない。 -/
theorem ch26_persistent_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (v : I → ℝ) (N : ℕ) :
    ch26Var w (fun i => (N : ℝ)*v i) = (N : ℝ)^2*ch26Var w v :=
  ch26_var_scale w (N : ℝ) v

theorem ch26_persistent_relative_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (v : I → ℝ) (N : ℕ) (hN : 0 < N) (hm : ch26Mean w v ≠ 0) :
    ch26Var w (fun i => (N : ℝ)*v i) / (ch26Mean w (fun i => (N : ℝ)*v i))^2 =
      ch26Var w v / (ch26Mean w v)^2 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [ch26_var_scale, ch26_mean_scale]
  field_simp [hn, hm] <;> ring

/-- 停止・逆行の確率。有限分布上の一つの事象であり、時計 POVM ではない。 -/
def ch26NonpositiveWeight {I : Type} [Fintype I] (w : Ch26Distribution I) (v : I → ℝ) : ℝ :=
  ch26Mean w (fun i => if v i ≤ 0 then 1 else 0)

/-- Cantelli 型の不等式を任意の非負シフト a について先に証明する。 -/
theorem ch26_shifted_reverse_bound {I : Type} [Fintype I] (w : Ch26Distribution I)
    (v : I → ℝ) (hm : 0 < ch26Mean w v) (a : ℝ) (ha : 0 ≤ a) :
    ch26NonpositiveWeight w v * (ch26Mean w v+a)^2 ≤ ch26Var w v+a^2 := by
  let m := ch26Mean w v
  have hpoint : ∀ i, (m+a)^2 * (if v i ≤ 0 then 1 else 0) ≤
      (ch26Center w v i-a)^2 := by
    intro i
    by_cases hi : v i ≤ 0
    · rw [if_pos hi, mul_one]
      change (m+a)^2 ≤ (v i-m-a)^2
      have hm' : 0 < m := hm
      have hprod : 0 ≤ (-v i)*(2*(m+a)-v i) := by
        apply mul_nonneg (neg_nonneg.mpr hi)
        linarith
      nlinarith only [hprod]
    · rw [if_neg hi, mul_zero]
      exact sq_nonneg _
  have h := ch26_mean_mono w _ _ hpoint
  rw [ch26_mean_scale] at h
  have he : (fun i => (ch26Center w v i-a)^2) =
      (fun i => (ch26Center w v i)^2 + (-2*a)*ch26Center w v i + a^2) := by
    funext i
    ring
  rw [he, ch26_mean_add, ch26_mean_add, ch26_mean_scale, ch26_center_mean_zero,
    ch26_mean_const] at h
  change (m+a)^2 * ch26NonpositiveWeight w v ≤ _ at h
  change ch26NonpositiveWeight w v * (m+a)^2 ≤ _
  have hh : (m+a)^2 * ch26NonpositiveWeight w v ≤ ch26Var w v+a^2 := by
    simpa only [ch26Var, mul_zero, add_zero] using h
  rw [mul_comm]
  exact hh

/-- 片側 Chebyshev (Cantelli) 上限。保存則から小さい分散が従うわけではない。 -/
theorem ch26_cantelli_reverse_bound {I : Type} [Fintype I] (w : Ch26Distribution I)
    (v : I → ℝ) (hm : 0 < ch26Mean w v) :
    ch26NonpositiveWeight w v ≤ ch26Var w v / ((ch26Mean w v)^2+ch26Var w v) := by
  let m := ch26Mean w v
  let V := ch26Var w v
  let P := ch26NonpositiveWeight w v
  have hm' : 0 < m := hm
  have hv : 0 ≤ V := ch26_var_nonneg w v
  have hden : 0 < m^2+V := add_pos_of_pos_of_nonneg (pow_pos hm' 2) hv
  have ha : 0 ≤ V/m := div_nonneg hv (le_of_lt hm')
  have h : P*(m+V/m)^2 ≤ V+(V/m)^2 := ch26_shifted_reverse_bound w v hm (V/m) ha
  have hm2 : 0 < m^2 := by positivity
  have hh := mul_le_mul_of_nonneg_right h (le_of_lt hm2)
  have hleft : (m+V/m)^2*m^2 = (m^2+V)^2 := by
    field_simp [ne_of_gt hm'] <;> ring
  have hright : (V+(V/m)^2)*m^2 = V*(m^2+V) := by
    field_simp [ne_of_gt hm'] <;> ring
  have h' : P*(m^2+V)^2 ≤ V*(m^2+V) := by
    calc
      P*(m^2+V)^2 = (P*(m+V/m)^2)*m^2 := by rw [← hleft]; ring
      _ ≤ (V+(V/m)^2)*m^2 := hh
      _ = V*(m^2+V) := hright
  change P ≤ V/(m^2+V)
  apply (le_div_iff₀ hden).2
  by_contra hn
  have hp : 0 < P*(m^2+V)-V := sub_pos.mpr (lt_of_not_ge hn)
  have hprod := mul_pos hp hden
  nlinarith only [hprod, h']

/-- 正の流パラメータ増分では、停止・逆行の事象は射影共役量の符号で決まる。 -/
theorem ch26_clock_increment_sign (b : ModelParameters) (n : Vec3) (z : PhasePoint)
    (s t : ℝ) (hst : s < t) :
    ch26ClockRead n (ch20ConstraintFlow b t z) ≤
      ch26ClockRead n (ch20ConstraintFlow b s z) ↔ ch26ClockRate n z ≤ 0 := by
  rw [ch26_clock_read_flow, ch26_clock_read_flow]
  constructor
  · intro h
    by_contra hn
    have hr : 0 < ch26ClockRate n z := lt_of_not_ge hn
    have hh := mul_lt_mul_of_pos_right hst hr
    linarith
  · intro hr
    have hh := mul_le_mul_of_nonpos_right (le_of_lt hst) hr
    linarith

/-- 逆行確率上限を、自由流に沿う実際の時計候補の増分へ適用する。 -/
theorem ch26_clock_reverse_bound {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n : Vec3) (z : I → PhasePoint) (s t : ℝ) (hst : s < t)
    (hm : 0 < ch26Mean w (fun i => ch26ClockRate n (z i))) :
    ch26Mean w (fun i => if ch26ClockRead n (ch26Flow b z t i) ≤
        ch26ClockRead n (ch26Flow b z s i) then 1 else 0) ≤
      ch26Var w (fun i => ch26ClockRate n (z i)) /
        ((ch26Mean w (fun i => ch26ClockRate n (z i)))^2+
          ch26Var w (fun i => ch26ClockRate n (z i))) := by
  have he : (fun i => if ch26ClockRead n (ch26Flow b z t i) ≤
        ch26ClockRead n (ch26Flow b z s i) then (1 : ℝ) else 0) =
      (fun i => if ch26ClockRate n (z i) ≤ 0 then 1 else 0) := by
    funext i
    simp only [ch26Flow, ch26_clock_increment_sign b n (z i) s t hst]
  rw [he]
  exact ch26_cantelli_reverse_bound w (fun i => ch26ClockRate n (z i)) hm

/-! ## 26.5　時計の較正と質量依存性 -/

/-- 正の射影速度を持つ各自由チャネルで、時計増分 τ を用いて流を再較正する。
    チャネルごとの s=τ/e であり、共通 s を要求してはいない。 -/
def ch26ClockCalibratedFlow (b : ModelParameters) (n : Vec3) (z : PhasePoint) (τ : ℝ) : PhasePoint :=
  ch20ConstraintFlow b (τ/ch26ClockRate n z) z

theorem ch26_clock_calibration (b : ModelParameters) (n : Vec3) (z : PhasePoint) (τ : ℝ)
    (he : ch26ClockRate n z ≠ 0) :
    ch26ClockRead n (ch26ClockCalibratedFlow b n z τ) = ch26ClockRead n z+τ := by
  unfold ch26ClockCalibratedFlow
  rw [ch26_clock_read_flow]
  have h : τ/ch26ClockRate n z * ch26ClockRate n z = τ := by
    field_simp [he]
  rw [h]

theorem ch26_calibrated_space (b : ModelParameters) (n a : Vec3) (z : PhasePoint) (τ : ℝ) :
    ch26SpaceRead a (ch26ClockCalibratedFlow b n z τ) = ch26SpaceRead a z +
      τ*(b.lightSpeed^2/ch26ClockRate n z)*dot3 a z.2.1 := by
  unfold ch26ClockCalibratedFlow
  rw [ch26_space_read_flow]
  unfold ch26SpaceRate
  ring

/-- 固定した時計増分でのチャネル別速度。射影速度は一般にチャネル依存。
    以下の代数恒等式は Lean の全域除算でも成立するが、物理時計としての
    解釈には各射影速度の正性（少なくとも非零性）が必要。 -/
def ch26CalibratedVelocity (b : ModelParameters) (n a : Vec3) (z : PhasePoint) : ℝ :=
  b.lightSpeed^2/ch26ClockRate n z * dot3 a z.2.1

theorem ch26_calibrated_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n a : Vec3) (z : I → PhasePoint) (τ : ℝ) :
    ch26Var w (fun i => ch26SpaceRead a (ch26ClockCalibratedFlow b n (z i) τ)) =
      ch26Var w (fun i => ch26SpaceRead a (z i)) +
      2*τ*ch26Cov w (fun i => ch26SpaceRead a (z i)) (fun i => ch26CalibratedVelocity b n a (z i)) +
      τ^2*ch26Var w (fun i => ch26CalibratedVelocity b n a (z i)) := by
  have he : (fun i => ch26SpaceRead a (ch26ClockCalibratedFlow b n (z i) τ)) =
      ch26Affine (fun i => ch26SpaceRead a (z i)) (fun i => ch26CalibratedVelocity b n a (z i)) τ := by
    funext i
    rw [ch26_calibrated_space]
    unfold ch26Affine ch26CalibratedVelocity
    ring
  rw [he, ch26_flow_variance]

/-- 質量殻から射影 e ≥ μ を得るための十分条件。
    r は横方向二乗ノルムの候補。分解の成立と r ≤ c²|p|² を明示的に要求。
    任意の時計方向について e ≥ μ が成立するわけではない。 -/
theorem ch26_shell_rate_lower (b : ModelParameters) (n : Vec3) (z : PhasePoint) (r : ℝ)
    (hs : phasePointOnShell b z) (hm : 0 ≤ b.massParameter)
    (he : 0 ≤ ch26ClockRate n z)
    (hdecomp : normSquared (temporalEnergy z) = (ch26ClockRate n z)^2+r)
    (hr : r ≤ b.lightSpeed^2*normSquared z.2.1) :
    b.massParameter ≤ ch26ClockRate n z := by
  have h := (freeMassShell_iff b z.2.1 (temporalEnergy z)).mp hs
  rw [hdecomp] at h
  have hsq : b.massParameter^2 ≤ (ch26ClockRate n z)^2 := by linarith
  by_contra hn
  have hlt : ch26ClockRate n z < b.massParameter := lt_of_not_ge hn
  have hp : 0 < (b.massParameter-ch26ClockRate n z)*(b.massParameter+ch26ClockRate n z) := by
    apply mul_pos (sub_pos.mpr hlt)
    linarith
  nlinarith only [hp, hsq]

/-- 共通 e の族でのみ、較正後速度の分散を運動量分散の定数倍とする。 -/
theorem ch26_common_rate_velocity_variance {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n a : Vec3) (z : I → PhasePoint) (e : ℝ)
    (he : ∀ i, ch26ClockRate n (z i) = e) :
    ch26Var w (fun i => ch26CalibratedVelocity b n a (z i)) =
      (b.lightSpeed^2/e)^2*ch26Var w (fun i => dot3 a (z i).2.1) := by
  have h : (fun i => ch26CalibratedVelocity b n a (z i)) =
      (fun i => (b.lightSpeed^2/e)*dot3 a (z i).2.1) := by
    funext i
    unfold ch26CalibratedVelocity
    rw [he i]
  rw [h, ch26_var_scale]

/-- 質量に依存する速度分散の上限（射影速度 e ≥ μ > 0）。 -/
theorem ch26_mass_velocity_bound (c μ e V : ℝ) (hm : 0 < μ) (he : μ ≤ e) (hV : 0 ≤ V) :
    (c^2/e)^2*V ≤ (c^2/μ)^2*V := by
  have he' : 0 < e := lt_of_lt_of_le hm he
  have h : c^2/e ≤ c^2/μ := by
    apply (div_le_div_iff₀ he' hm).2
    exact mul_le_mul_of_nonneg_left he (sq_nonneg c)
  have h0 : 0 ≤ c^2/e := div_nonneg (sq_nonneg c) (le_of_lt he')
  have h1 : 0 ≤ c^2/μ := div_nonneg (sq_nonneg c) (le_of_lt hm)
  have hsq : (c^2/e)^2 ≤ (c^2/μ)^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg h1 h0)
    nlinarith only [hp]
  exact mul_le_mul_of_nonneg_right hsq hV

/-- 共分散零・共通射影速度・e ≥ μ の場合に限る空間分散の上限。
    初期分散や運動量分散の質量依存性は別途検討する。 -/
theorem ch26_mass_spreading_bound {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n a : Vec3) (z : I → PhasePoint) (τ e : ℝ)
    (hm : 0 < b.massParameter) (he : b.massParameter ≤ e)
    (hcommon : ∀ i, ch26ClockRate n (z i) = e)
    (hcov : ch26Cov w (fun i => ch26SpaceRead a (z i))
      (fun i => ch26CalibratedVelocity b n a (z i)) = 0) :
    ch26Var w (fun i => ch26SpaceRead a (ch26ClockCalibratedFlow b n (z i) τ)) ≤
      ch26Var w (fun i => ch26SpaceRead a (z i)) +
        τ^2*((b.lightSpeed^2/b.massParameter)^2*ch26Var w (fun i => dot3 a (z i).2.1)) := by
  rw [ch26_calibrated_variance, hcov, mul_zero, add_zero,
    ch26_common_rate_velocity_variance w b n a z e hcommon]
  have hv := ch26_mass_velocity_bound
    b.lightSpeed b.massParameter e
    (ch26Var w (fun i => dot3 a (z i).2.1))
    hm he (ch26_var_nonneg w _)
  have hp := mul_le_mul_of_nonneg_left hv (sq_nonneg τ)
  linarith only [hp]

/-- 同一の初期分散・運動量分散、共分散零という比較条件下の質量上限の順序。
    これは実際の波束分散が任意の異なる模型で質量に単調という主張ではない。 -/
theorem ch26_mass_envelope_monotone (c μ₁ μ₂ V₀ Vp τ : ℝ)
    (h₁ : 0 < μ₁) (h₁₂ : μ₁ ≤ μ₂) (hV : 0 ≤ Vp) :
    V₀ + τ^2 * ((c^2 / μ₂)^2 * Vp) ≤
      V₀ + τ^2 * ((c^2 / μ₁)^2 * Vp) := by
  have hv := ch26_mass_velocity_bound c μ₁ μ₂ Vp h₁ h₁₂ hV
  have hp := mul_le_mul_of_nonneg_left hv (sq_nonneg τ)
  linarith only [hp]

/-- μ=mc² の較正で c²/μ=1/m。質量パラメータと質量の区別を明示する。 -/
theorem ch26_mass_units (c m : ℝ) (hc : c ≠ 0) (hm : m ≠ 0) :
    c^2/(m*c^2) = 1/m := by
  field_simp [hc, hm] <;> ring
/-- 正の枝 e≥μ と非相対論的な小さな相対偏差 e≤(1+ε)μ の下での速度係数の挟み撃ち。
    近似条件自体を任意の質量殻から導出したとは主張しない。 -/
theorem ch26_nonrelativistic_coefficient (c μ e ε : ℝ)
    (hm : 0 < μ) (he : μ ≤ e) (hε : 0 ≤ ε) (hupper : e ≤ (1+ε)*μ) :
    c^2/((1+ε)*μ) ≤ c^2/e ∧ c^2/e ≤ c^2/μ := by
  have he' : 0 < e := lt_of_lt_of_le hm he
  have hd : 0 < (1+ε)*μ := mul_pos (by linarith) hm
  constructor
  · apply (div_le_div_iff₀ hd he').2
    exact mul_le_mul_of_nonneg_left hupper (sq_nonneg c)
  · apply (div_le_div_iff₀ he' hm).2
    exact mul_le_mul_of_nonneg_left he (sq_nonneg c)

/-! ## 26.6　監査対象
    証明の検査は実際の lake build と #print axioms の出力で行う。
    有限初期分布・時計較正・共分散零・共通 e は定理の入力。
    分散は指定ラベルの分散であり、一般の量子位置演算子の分散ではない。
    自由流での分散増大と、環境への情報流出は異なる機構である。 -/

#print axioms ch26_flow_mean
#print axioms ch26_fluctuation_decomposition
#print axioms ch26_flow_covariance
#print axioms ch26_clock_variance
#print axioms ch26_temporal_vector_mean
#print axioms ch26_persistent_relative_variance
#print axioms ch26_cantelli_reverse_bound
#print axioms ch26_clock_reverse_bound
#print axioms ch26_shell_rate_lower
#print axioms ch26_mass_spreading_bound
#print axioms ch26_mass_envelope_monotone
#print axioms ch26_nonrelativistic_coefficient

end TemporalReconstruction
