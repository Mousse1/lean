module

public import PhaseSpace.Ch27_ConservativeScatteringInference
public import PhaseSpace.Ch15_DecoherenceArrow

/-!
# 第二十八章　自由な広がりと環境記録による制約

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
実行：lake build +PhaseSpace.Ch28_SpreadingDecoherenceCompetition

目的：Ch26 の自由分散、Ch27 の間接測定、Ch15 の環境記録を接続する。
* 有限確率分布 ν から位相キックの混合とその環境への純粋状態拡張を構成する。
  空間側は q·(x-x')/ℏ、時間側は -ΔE·(T-T')/ℏ を選ぶ。
  ν、座標の較正、相互作用の形、記録の独立性は入力。実際の散乱率や
  質量殻を保つ運動量交換の Hamiltonian を導出したとは主張しない。
* 位相キックはラベルの対角確率を保持する。従って自由流で形成された
  分散と、非対角成分の減衰は同時に存在し得る。ただし一般の反復散乱で
  自由流の分布が保持されるわけではない（反跳・運動量拡散を含まない）。
* 長距離コヒーレンスの上限には、対象の分離したラベル対についての
  一様な重なり上限を要求する。有限離散分布では再位相化もあり得る。
* 質量による自由分散の抑制と、環境による干渉性の抑制を別々に評価。
  質量だけから環境の識別能や普遍的な局在上限は得られない。
* 環境の指定基底を直接読んでも情報がない場合と、環境状態自体が
  異なる場合を区別。Ch27 の条件付き分散と非選択的な混合化は別の量。
* 既存章を変更しない。末尾の公理依存表示はローカル監査用。
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 28.1　共役量の移動分布と位相平均 -/

/-- 角度は無次元。ν は規格化された有限キック分布。 -/
def ch28Characteristic {R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : R → ℝ) : ℂ :=
  ∑ r, (ν.weight r : ℂ) * phase (a r)

theorem ch28_phase_zero : phase 0 = 1 := by
  simp [phase]

theorem ch28_characteristic_unit_bound {R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : R → ℝ) : ‖ch28Characteristic ν a‖ ≤ 1 := by
  classical
  unfold ch28Characteristic
  calc
    ‖∑ r, (ν.weight r : ℂ) * phase (a r)‖ ≤
        ∑ r, ‖(ν.weight r : ℂ) * phase (a r)‖ := norm_sum_le _ _
    _ = ∑ r, ν.weight r := by
      apply Finset.sum_congr rfl
      intro r _
      simp [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ν.nonneg r), phase_norm]
    _ = 1 := ν.total

theorem ch28_characteristic_zero {R : Type} [Fintype R]
    (ν : Ch26Distribution R) : ch28Characteristic ν (fun _ => 0) = 1 := by
  unfold ch28Characteristic
  simp only [ch28_phase_zero, mul_one]
  exact_mod_cast ν.total

/-- 位相の差に感応する環境重なり。 -/
def ch28Gamma {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i j : I) : ℂ :=
  ch28Characteristic ν (fun r => a i r - a j r)

theorem ch28_gamma_bound {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i j : I) :
    ‖ch28Gamma ν a i j‖ ≤ 1 := ch28_characteristic_unit_bound ν _

theorem ch28_gamma_diag {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i : I) : ch28Gamma ν a i i = 1 := by
  simpa only [ch28Gamma, sub_self] using ch28_characteristic_zero ν

/-- 位置の三成分と移動運動量から位相を与える候補。 -/
def ch28SpatialAngle {I R : Type} (b : ModelParameters)
    (x : I → Vec3) (q : R → Vec3) (i : I) (r : R) : ℝ := dot3 (q r) (x i) / b.hbar

/-- 時間的座標と共役量移動についての符号規約は Ch20 と同じ。 -/
def ch28TemporalAngle {I R : Type} (b : ModelParameters)
    (T : I → Vec3) (dE : R → Vec3) (i : I) (r : R) : ℝ :=
  -dot3 (dE r) (T i) / b.hbar

theorem ch28_spatial_difference {I R : Type} (b : ModelParameters)
    (x : I → Vec3) (q : R → Vec3) (i j : I) (r : R) :
    ch28SpatialAngle b x q i r - ch28SpatialAngle b x q j r =
      (dot3 (q r) (x i) - dot3 (q r) (x j)) / b.hbar := by
  unfold ch28SpatialAngle
  ring

theorem ch28_temporal_difference {I R : Type} (b : ModelParameters)
    (T : I → Vec3) (dE : R → Vec3) (i j : I) (r : R) :
    ch28TemporalAngle b T dE i r - ch28TemporalAngle b T dE j r =
      -(dot3 (dE r) (T i) - dot3 (dE r) (T j)) / b.hbar := by
  unfold ch28TemporalAngle
  ring

/-! ## 28.2　環境記録の構成と縮約（Ch15） -/

/-- ν を環境の振幅に持ち上げ、各対象ラベルの位相を記録する。 -/
def ch28Record {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i : I) : TemporalAmplitude R :=
  fun r => (Real.sqrt (ν.weight r) : ℂ) * phase (a i r)

theorem ch28_record_weight {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i : I) (r : R) :
    bornWeight (ch28Record ν a i) r = ν.weight r := by
  simp [bornWeight, ch28Record, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg (ν.weight r)),
    phase_norm, Real.sq_sqrt (ν.nonneg r)]

theorem ch28_record_normalized {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i : I) :
    IsNormalized (ch28Record ν a i) := by
  change totalWeight (ch28Record ν a i) = 1
  unfold totalWeight
  simp only [ch28_record_weight, ν.total]

/-- 位相平均は、構成した環境状態の内積そのものである。 -/
theorem ch28_scattering_overlap {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (i j : I) :
    ch15Overlap (ch28Record ν a) i j = ch28Gamma ν a i j := by
  classical
  unfold ch15Overlap temporalInner ch28Gamma ch28Characteristic
  apply Finset.sum_congr rfl
  intro r _
  have hs : (Real.sqrt (ν.weight r) : ℂ) * (Real.sqrt (ν.weight r) : ℂ) =
      (ν.weight r : ℂ) := by
    exact_mod_cast (show Real.sqrt (ν.weight r) * Real.sqrt (ν.weight r) = ν.weight r by
      rw [← pow_two, Real.sq_sqrt (ν.nonneg r)])
  have hstar : star (Real.sqrt (ν.weight r) : ℂ) = (Real.sqrt (ν.weight r) : ℂ) := by simp
  simp only [ch28Record, star_mul, hstar, ch6_star_phase]
  calc
    _ = ((Real.sqrt (ν.weight r) : ℂ) * (Real.sqrt (ν.weight r) : ℂ)) *
        (phase (a i r) * phase (-a j r)) := by ring
    _ = _ := by rw [hs, ← phase_add, sub_eq_add_neg]

/-- 非選択状態の位相キック混合。入力行列の正性は物理的解釈の条件。 -/
def ch28Dephase {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (A : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => A i j * ch28Gamma ν a i j

/-- 純粋な対象と環境との相関を縮約すると、位相平均を得る。 -/
theorem ch28_reduced_record {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) :
    ch15Reduced (ch15Joint u (ch28Record ν a)) = ch28Dephase ν a (ch2Outer u) := by
  funext i j
  rw [ch15_reduced_factor, ch28_scattering_overlap] <;> rfl

theorem ch28_dephase_diagonal {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (A : Ch2Matrix I) (i : I) :
    ch28Dephase ν a A i i = A i i := by
  simp [ch28Dephase, ch28_gamma_diag]

theorem ch28_coherence_decay {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (A : Ch2Matrix I) (i j : I) :
    ‖ch28Dephase ν a A i j‖ ≤ ‖A i j‖ := by
  rw [ch28Dephase, norm_mul]
  calc
    _ ≤ ‖A i j‖ * 1 := mul_le_mul_of_nonneg_left (ch28_gamma_bound ν a i j) (norm_nonneg _)
    _ = _ := mul_one _

/-- 各位相キックの混合としての行列表現。 -/
theorem ch28_random_phase_matrix {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ)
    (A : Ch2Matrix I) (i j : I) :
    ch28Dephase ν a A i j =
      ∑ r, (ν.weight r : ℂ) *
        (phase (a i r) * A i j * star (phase (a j r))) := by
  unfold ch28Dephase ch28Gamma ch28Characteristic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change
    A i j * ((ν.weight r : ℂ) * phase (a i r - a j r)) =
      (ν.weight r : ℂ) *
        (phase (a i r) * A i j * star (phase (a j r)))
  rw [ch6_star_phase, sub_eq_add_neg, phase_add]
  ring

/-! ## 28.3　環境の読出しと逆推定（Ch27） -/

/-- ここでの積基底読出しはキックラベル r の直接読出しであり、
    環境の位相に感応する別の測定ではない。 -/
def ch28JointAmplitude {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) :
    TemporalAmplitude (I × R) := fun p => u p.1 * ch28Record ν a p.1 p.2

theorem ch28_joint_born {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (i : I) (r : R) :
    bornWeight (ch28JointAmplitude ν a u) (i,r) = bornWeight u i * ν.weight r := by
  calc
    _ = bornWeight u i * bornWeight (ch28Record ν a i) r := by
      simp only [bornWeight, ch28JointAmplitude, norm_mul, mul_pow]
    _ = _ := by rw [ch28_record_weight]

theorem ch28_joint_normalized {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u) :
    IsNormalized (ch28JointAmplitude ν a u) := by
  change totalWeight (ch28JointAmplitude ν a u) = 1
  change totalWeight u = 1 at hu
  unfold totalWeight at hu ⊢
  rw [Fintype.sum_prod_type]
  simp only [ch28_joint_born, ← Finset.mul_sum, ν.total, mul_one]
  exact hu

/-- 位相記録を持つ場合にも、キック基底での直接統計は独立。 -/
def ch28DirectJoint {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u) :
    Ch27Joint I R := ch27BornJoint (ch28JointAmplitude ν a u) (ch28_joint_normalized ν a u hu)

theorem ch28_direct_joint_weight {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u)
    (i : I) (r : R) : (ch28DirectJoint ν a u hu).weight i r = bornWeight u i * ν.weight r :=
  ch28_joint_born ν a u i r

theorem ch28_direct_record_marginal {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u)
    (i : I) : (ch27TargetDistribution (ch28DirectJoint ν a u hu)).weight i = bornWeight u i := by
  change (∑ r, (ch28DirectJoint ν a u hu).weight i r) = _
  simp only [ch28_direct_joint_weight, ← Finset.mul_sum, ν.total, mul_one]

/-- キック基底そのものの確率は対象ラベルから独立。位相情報は別の測定で読む。 -/
theorem ch28_direct_record_mass {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u)
    (r : R) : ch27RecordMass (ch28DirectJoint ν a u hu) r = ν.weight r := by
  change totalWeight u = 1 at hu
  unfold totalWeight at hu
  unfold ch27RecordMass
  rw [show (∑ i, (ch28DirectJoint ν a u hu).weight i r) =
      ∑ i, bornWeight u i * ν.weight r by
    apply Finset.sum_congr rfl
    intro i _
    exact ch28_direct_joint_weight ν a u hu i r]
  rw [← Finset.sum_mul, hu, one_mul]

theorem ch28_direct_record_blind {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u)
    (r : R) (hr : 0 < ch27RecordMass (ch28DirectJoint ν a u hu) r) (i : I) :
    (ch27Posterior (ch28DirectJoint ν a u hu) r hr).weight i = bornWeight u i := by
  change (ch28DirectJoint ν a u hu).weight i r /
    ch27RecordMass (ch28DirectJoint ν a u hu) r = bornWeight u i
  have hp : 0 < ν.weight r := by
    simpa only [ch28_direct_record_mass] using hr
  rw [ch28_direct_joint_weight, ch28_direct_record_mass]
  field_simp [ne_of_gt hp] <;> ring

/-- 位相キックは対角であるため、同じラベルで対角な制約の許容支持を保つ。
    これは反跳を伴う一般散乱の保存則ではない。 -/
theorem ch28_dephase_support {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (A : Ch2Matrix I)
    (C : I → ℝ) (hA : ∀ i j, C i ≠ 0 ∨ C j ≠ 0 → A i j = 0) :
    ∀ i j, C i ≠ 0 ∨ C j ≠ 0 → ch28Dephase ν a A i j = 0 := by
  intro i j h
  simp [ch28Dephase, hA i j h]

theorem ch28_direct_record_inference_bound {I R : Type} [Fintype I] [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u)
    (f : I → ℝ) :
    ch27ExpectedPosteriorVar (ch28DirectJoint ν a u hu) f ≤
      ch26Var (ch27TargetDistribution (ch28DirectJoint ν a u hu)) f :=
  ch27_expected_uncertainty_reduction _ _

/-! ## 28.4　独立な記録の反復と長距離コヒーレンス -/

/-- 各段で独立に準備した環境を捨てる限定模型。
    自由なラベル移動は角度 a k に反映できるが、ラベル間の遷移は含まない。 -/
def ch28History {I R : Type} [Fintype R]
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I) :
    ℕ → Ch2Matrix I
  | 0 => A
  | n+1 => ch28Dephase (ν n) (a n) (ch28History ν a A n)

theorem ch28_history_diagonal {I R : Type} [Fintype R]
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (n : ℕ) (i : I) : ch28History ν a A n i i = A i i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ch28Dephase (ν n) (a n) (ch28History ν a A n) i i = _
    rw [ch28_dephase_diagonal, ih]

theorem ch28_history_entry {I R : Type} [Fintype R]
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (n : ℕ) (i j : I) :
    ch28History ν a A n i j = A i j * ∏ k ∈ Finset.range n, ch28Gamma (ν k) (a k) i j := by
  induction n with
  | zero => simp [ch28History]
  | succ n ih =>
    change ch28History ν a A n i j * ch28Gamma (ν n) (a n) i j = _
    rw [ih, Finset.prod_range_succ]
    ring

/-- 一様な重なり上限 η を持つラベル対についての幾何減衰。 -/
theorem ch28_repeated_scattering_bound {I R : Type} [Fintype R]
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (n : ℕ) (i j : I) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ k, ‖ch28Gamma (ν k) (a k) i j‖ ≤ η) :
    ‖ch28History ν a A n i j‖ ≤ ‖A i j‖ * η^n := by
  induction n with
  | zero => simp [ch28History]
  | succ n ih =>
    change ‖ch28History ν a A n i j * ch28Gamma (ν n) (a n) i j‖ ≤ _
    rw [norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (h n) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hη _))

/-- 距離 L 以上の非対角成分の二乗和。L>0 なら対角を除く。
    x は指定された一次元射影の較正値。三次元距離へも同様に拡張可能。 -/
def ch28LongCoherence {I : Type} [Fintype I] (x : I → ℝ) (L : ℝ) (A : Ch2Matrix I) : ℝ :=
  ∑ i, ∑ j, if L ≤ |x i - x j| then ‖A i j‖^2 else 0

theorem ch28_long_coherence_nonneg {I : Type} [Fintype I]
    (x : I → ℝ) (L : ℝ) (A : Ch2Matrix I) : 0 ≤ ch28LongCoherence x L A := by
  unfold ch28LongCoherence
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

/-- 観測時点の距離で選んだ対が各段で一様な重なり上限を満たす場合。
    距離そのものから η<1 が自動的に従うわけではない。 -/
theorem ch28_long_range_coherence {I R : Type} [Fintype I] [Fintype R]
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (x : I → ℝ) (L η : ℝ) (n : ℕ) (hη : 0 ≤ η)
    (h : ∀ i j, L ≤ |x i-x j| → ∀ k, ‖ch28Gamma (ν k) (a k) i j‖ ≤ η) :
    ch28LongCoherence x L (ch28History ν a A n) ≤
      η^(2*n) * ch28LongCoherence x L A := by
  classical
  unfold ch28LongCoherence
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : L ≤ |x i-x j|
  · simp only [if_pos hij]
    have hb := ch28_repeated_scattering_bound ν a A n i j η hη (h i j hij)
    have h0 : 0 ≤ ‖A i j‖ * η^n := mul_nonneg (norm_nonneg _) (pow_nonneg hη _)
    have hs : ‖ch28History ν a A n i j‖^2 ≤ (‖A i j‖ * η^n)^2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hb hb (norm_nonneg _) h0
    calc
      _ ≤ (‖A i j‖ * η^n)^2 := hs
      _ = _ := by
        rw [mul_pow, show 2*n = n*2 by omega, pow_mul]
        ring
  · simp [hij]

/-! ## 28.5　自由流との競合、質量依存性（Ch26） -/

/-- 自由ラベルの分散は Ch26 のまま、環境記録は非対角を減衰させる。
    A の対角と w の対応を明示する。この結論は反跳のない比較模型。 -/
theorem ch28_spread_and_coherence {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (f v : I → ℝ) (s : ℝ)
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (n : ℕ) (hdiag : ∀ i, (A i i).re = w.weight i) (L η : ℝ) (hη : 0 ≤ η)
    (h : ∀ i j, L ≤ |ch26Affine f v s i - ch26Affine f v s j| →
      ∀ k, ‖ch28Gamma (ν k) (a k) i j‖ ≤ η) :
    (∀ i, (ch28History ν a A n i i).re = w.weight i) ∧
    ch26Var w (ch26Affine f v s) = ch26Var w f + 2*s*ch26Cov w f v + s^2*ch26Var w v ∧
    ch28LongCoherence (ch26Affine f v s) L (ch28History ν a A n) ≤
      η^(2*n) * ch28LongCoherence (ch26Affine f v s) L A := by
  refine ⟨?_, ch26_flow_variance w f v s, ?_⟩
  · intro i
    rw [ch28_history_diagonal]
    exact hdiag i
  · exact ch28_long_range_coherence ν a A _ L η n hη h

/-- 二重の制約：共通時計射影速度と共分散零を持つ Ch26 の自由流に、
    同じラベルの対角確率を保持する環境記録を付加する。
    質量の増加と η の減少の間の因果関係は仮定も結論にもしない。 -/
theorem ch28_double_constraint {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (b : ModelParameters) (clock axis : Vec3)
    (z : I → PhasePoint) (τ e : ℝ)
    (hm : 0 < b.massParameter) (he : b.massParameter ≤ e)
    (hcommon : ∀ i, ch26ClockRate clock (z i) = e)
    (hcov : ch26Cov w (fun i => ch26SpaceRead axis (z i))
      (fun i => ch26CalibratedVelocity b clock axis (z i)) = 0)
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (hdiag : ∀ i, (A i i).re = w.weight i) (n : ℕ) (L η : ℝ) (hη : 0 ≤ η)
    (h : ∀ i j, L ≤ |ch26SpaceRead axis (ch26ClockCalibratedFlow b clock (z i) τ) -
      ch26SpaceRead axis (ch26ClockCalibratedFlow b clock (z j) τ)| →
      ∀ k, ‖ch28Gamma (ν k) (a k) i j‖ ≤ η) :
    (∀ i, (ch28History ν a A n i i).re = w.weight i) ∧
    ch26Var w (fun i => ch26SpaceRead axis (ch26ClockCalibratedFlow b clock (z i) τ)) ≤
      ch26Var w (fun i => ch26SpaceRead axis (z i)) +
        τ^2*((b.lightSpeed^2/b.massParameter)^2*ch26Var w (fun i => dot3 axis (z i).2.1)) ∧
    ch28LongCoherence (fun i => ch26SpaceRead axis (ch26ClockCalibratedFlow b clock (z i) τ)) L
      (ch28History ν a A n) ≤ η^(2*n) *
      ch28LongCoherence (fun i => ch26SpaceRead axis (ch26ClockCalibratedFlow b clock (z i) τ)) L A := by
  refine ⟨?_, ch26_mass_spreading_bound w b clock axis z τ e hm he hcommon hcov, ?_⟩
  · intro i
    rw [ch28_history_diagonal]
    exact hdiag i
  · exact ch28_long_range_coherence ν a A _ L η n hη h

/-! ## 28.6　反例：大きな分散と小さな干渉性 -/

/-- 二つの等確率キック。二つの位置候補の相対角が 0, π となるよう選ぶ。
    同じ構成を時間側の角度に対しても検査できる。 -/
def ch28BinaryAngle (i r : Fin 2) : ℝ := if i = 1 ∧ r = 1 then Real.pi else 0

theorem ch28_binary_gamma_zero : ch28Gamma ch27Fair ch28BinaryAngle 1 0 = 0 := by
  norm_num [ch28Gamma, ch28Characteristic, ch28BinaryAngle, ch27Fair, Fin.sum_univ_two,
    ch28_phase_zero, ch6_phase_pi]

/-- 等確率の純粋な二モード状態を表す行列。 -/
def ch28BinaryMatrix : Ch2Matrix (Fin 2) := fun _ _ => (1/2 : ℂ)

theorem ch28_binary_coherence_erased :
    ch28Dephase ch27Fair ch28BinaryAngle ch28BinaryMatrix 1 0 = 0 := by
  simp [ch28Dephase, ch28_binary_gamma_zero]

theorem ch28_binary_diag_kept (i : Fin 2) :
    ch28Dephase ch27Fair ch28BinaryAngle ch28BinaryMatrix i i = (1/2 : ℂ) := by
  rw [ch28_dephase_diagonal]
  rfl

/-- 任意の長さ倍率 D で座標分散が D²/4。コヒーレンスが消えても
    分散を小さくする必要はない。角度は較正されたキックの条件であり、
    同一の固定散乱分布について全距離で完全減衰するという主張ではない。 -/
theorem ch28_spread_without_coherence (D : ℝ) :
    ch26Var ch27Fair (fun i => D * ch27BinaryValue i) = D^2/4 ∧
    ch28Dephase ch27Fair ch28BinaryAngle ch28BinaryMatrix 1 0 = 0 ∧
    (∀ i, ch28Dephase ch27Fair ch28BinaryAngle ch28BinaryMatrix i i = (1/2 : ℂ)) := by
  refine ⟨?_, ch28_binary_coherence_erased, ch28_binary_diag_kept⟩
  rw [ch26_var_scale, ch27_blind_example_nontrivial.1]
  ring

/-- 位相差が全キックで零なら、記録数・共役量の大きさにかかわらず減衰しない。 -/
theorem ch28_no_distinguishing_phase {I R : Type} [Fintype R]
    (ν : Ch26Distribution R) (a : I → R → ℝ) (A : Ch2Matrix I) (i j : I)
    (h : ∀ r, a i r = a j r) : ch28Dephase ν a A i j = A i j := by
  have hg : ch28Gamma ν a i j = 1 := by
    unfold ch28Gamma
    have he : (fun r => a i r - a j r) = (fun _ : R => (0 : ℝ)) := by
      funext r
      rw [h r, sub_self]
    rw [he, ch28_characteristic_zero]
  simp [ch28Dephase, hg]

/-! ## 28.7　公理依存の監査（ローカルビルドで確認） -/
#print axioms ch28_characteristic_unit_bound
#print axioms ch28_record_normalized
#print axioms ch28_scattering_overlap
#print axioms ch28_reduced_record
#print axioms ch28_random_phase_matrix
#print axioms ch28_direct_record_blind
#print axioms ch28_dephase_support
#print axioms ch28_direct_record_marginal
#print axioms ch28_history_entry
#print axioms ch28_long_range_coherence
#print axioms ch28_spread_and_coherence
#print axioms ch28_double_constraint
#print axioms ch28_spread_without_coherence
#print axioms ch28_no_distinguishing_phase

end TemporalReconstruction
