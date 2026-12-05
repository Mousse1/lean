module

public import PhaseSpace.Ch01_Fou

/-!
# 第一部　基礎仮定と数学的限界
# 第二章　古典的空間と時間的量子状態の両立
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応する mathlib を想定。
第一章 PhaseSpace.Ch01_Fou の定義・定理を継承する。
本ファイルの実コンパイルは未確認。

### 継承する物理的仮定
F1–F4：三次元の空間・時間的物理量、それぞれの正準共役量、
P=-E、自由質量殻、時間側の複素振幅・正定値内積・Born 則。

### 本章で明示的に採用する有限模型の構成条件
B1. 古典的空間相空間を有限ラベル Z で代表させる。各ラベルに x,p を割り当てる。
    I は有限直交時間モード。各モードに候補エネルギーベクトル E を割り当てる。
    Z と I の有限性や直交モードによる表示は構成条件であり、三次元性からは従わない。
B2. 状態は Z ごとの非規格化時間側密度行列で表す。各ブロックは正半定値、
    Hermitian、全ブロックのトレースの和は1。古典ラベル間の振幅は加算しない。
    密度行列・確率的混合は時間側の量子的測定原理を混合状態へ拡張する入力である。
B3. 自由チャネルの許容モードを自由質量殻で選ぶ。非許容モードへの行・列を零とする。
    一般の制約・相互作用中の質量殻は第五章で扱う。
B4. 明示した単位絶対値の時間側位相変換は候補操作。物理的な操作としての実装は未決。

### 証明範囲
有限ブロック状態の正性・規格化・許容モードの存在、純粋な内部状態からの構成、
凸混合、古典的周辺確率・条件付き時間モード確率、時間側位相操作の保存性、
同一の古典ラベル・自由質量殻で位相コヒーレンスが変わる具体例。

Z×I の係数は全体の量子的 Hilbert 空間を意味しない。異なる Z 間に量子干渉を
定義しない。純粋な内部ブロックの集まりが任意の混合状態を表すとも仮定しない。
時間モードの量子化の幾何学的起源、一般の混合力学、空間的 CCR、実際の時計、
位置干渉、連続極限は本章の結論ではない。特に古典ラベルの分布と量子的な
位置分布の区別を維持する。第三章ではこの制限を不可能性定理として利用する。

実行：lake build +PhaseSpace.Ch02_Hybrid
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 2.1　空間の古典ラベルと時間側の許容モード -/

structure Ch2Labels (Z I : Type) where
  position : Z → SpaceCoordinates
  momentum : Z → SpatialMomenta
  energy : I → EnergyVector

/-- 時間的座標そのものはまだモードラベルと同一視しない。 -/
def ch2Allowed (b : ModelParameters) {Z I : Type} (L : Ch2Labels Z I)
    (z : Z) (i : I) : Prop :=
  onFreeMassShell b (L.momentum z) (L.energy i)

theorem ch2_allowed_iff (b : ModelParameters) {Z I : Type} (L : Ch2Labels Z I)
    (z : Z) (i : I) :
    ch2Allowed b L z i ↔
      normSquared (L.energy i) = b.lightSpeed ^ 2 * normSquared (L.momentum z) +
        b.massParameter ^ 2 :=
  freeMassShell_iff b _ _

/-- 任意の一つの古典的運動量には少なくとも一つの自由質量殻モードがある。
    既に固定した有限モード族に必ず含まれるという主張ではない。 -/
theorem ch2_label_energy_exists (b : ModelParameters) (p : SpatialMomenta) :
    ∃ E : EnergyVector, onFreeMassShell b p E := freeMassShell_exists b p

/-! ## 2.2　有限ブロック振幅と確率的重み

各 z に属する内部純粋振幅 u z を非規格化で扱う。
異なる z の成分間の複素内積は物理的なコヒーレンスとして用いない。
-/

abbrev Ch2BlockAmplitude (Z I : Type) := Z → TemporalAmplitude I

def ch2BlockWeight {Z I : Type} [Fintype I] (u : Ch2BlockAmplitude Z I) (z : Z) : ℝ :=
  totalWeight (u z)

def ch2TotalWeight {Z I : Type} [Fintype Z] [Fintype I]
    (u : Ch2BlockAmplitude Z I) : ℝ := ∑ z, ch2BlockWeight u z

def Ch2AmplitudePhysical {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (u : Ch2BlockAmplitude Z I) : Prop :=
  ch2TotalWeight u = 1 ∧ ∀ z i, ¬ allowed z i → u z i = 0

theorem ch2_blockWeight_nonneg {Z I : Type} [Fintype I]
    (u : Ch2BlockAmplitude Z I) (z : Z) : 0 ≤ ch2BlockWeight u z :=
  totalWeight_nonneg (u z)

theorem ch2_totalWeight_nonneg {Z I : Type} [Fintype Z] [Fintype I]
    (u : Ch2BlockAmplitude Z I) : 0 ≤ ch2TotalWeight u := by
  unfold ch2TotalWeight
  exact Finset.sum_nonneg (fun z _ => ch2_blockWeight_nonneg u z)

theorem ch2_blockWeight_le_total {Z I : Type} [Fintype Z] [Fintype I]
    (u : Ch2BlockAmplitude Z I) (z : Z) : ch2BlockWeight u z ≤ ch2TotalWeight u := by
  classical
  unfold ch2TotalWeight
  exact Finset.single_le_sum (fun j _ => ch2_blockWeight_nonneg u j) (Finset.mem_univ z)

theorem ch2_totalWeight_zero_iff {Z I : Type} [Fintype Z] [Fintype I]
    (u : Ch2BlockAmplitude Z I) : ch2TotalWeight u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext z
    have hz := ch2_blockWeight_le_total u z
    rw [h] at hz
    have hw : ch2BlockWeight u z = 0 := le_antisymm hz (ch2_blockWeight_nonneg u z)
    exact (totalWeight_eq_zero_iff (u z)).mp hw
  · intro h
    subst u
    simp [ch2TotalWeight, ch2BlockWeight, totalWeight, bornWeight]

theorem ch2_forbidden_amplitude_weight {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (u : Ch2BlockAmplitude Z I)
    (hu : Ch2AmplitudePhysical allowed u) (z : Z) (i : I) (hi : ¬ allowed z i) :
    bornWeight (u z) i = 0 := by
  simp [bornWeight, hu.2 z i hi]

/-- 古典ラベル z₀ と時間モード i₀ のみに支持を持つ状態。 -/
def ch2BasisBlock {Z I : Type} (z₀ : Z) (i₀ : I) : Ch2BlockAmplitude Z I := by
  classical
  exact fun z => if z = z₀ then basisAmplitude i₀ else 0

theorem ch2_basisBlock_weight {Z I : Type} [Fintype I] [DecidableEq Z] (z₀ z : Z) (i₀ : I) :
    ch2BlockWeight (ch2BasisBlock z₀ i₀) z = if z = z₀ then 1 else 0 := by
  classical
  by_cases h : z = z₀
  · simpa [ch2BlockWeight, ch2BasisBlock, h, IsNormalized] using
      (basisAmplitude_normalized i₀ : IsNormalized (basisAmplitude i₀))
  · simp [ch2BlockWeight, ch2BasisBlock, h, totalWeight, bornWeight]

theorem ch2_basisBlock_physical {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (z₀ : Z) (i₀ : I) (ha : allowed z₀ i₀) :
    Ch2AmplitudePhysical allowed (ch2BasisBlock z₀ i₀) := by
  classical
  constructor
  · unfold ch2TotalWeight
    simp_rw [ch2_basisBlock_weight]
    simp
  · intro z i hnot
    by_cases hz : z = z₀
    · subst z
      have hi : i ≠ i₀ := by
        intro he
        subst i
        exact hnot ha
      simp [ch2BasisBlock, basisAmplitude, hi]
    · simp [ch2BasisBlock, hz]

theorem ch2_amplitude_exists_iff {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) :
    (∃ u : Ch2BlockAmplitude Z I, Ch2AmplitudePhysical allowed u) ↔
      ∃ z i, allowed z i := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    by_contra hn
    have hz : u = 0 := by
      funext z i
      exact hu.2 z i (fun ha => hn ⟨z, i, ha⟩)
    have hw := (ch2_totalWeight_zero_iff u).mpr hz
    linarith [hu.1]
  · rintro ⟨z, i, ha⟩
    exact ⟨ch2BasisBlock z i, ch2_basisBlock_physical allowed z i ha⟩

/-! ## 2.3　混合状態：古典ラベルごとの時間側密度行列 -/

abbrev Ch2Matrix (I : Type) := I → I → ℂ
abbrev Ch2Density (Z I : Type) := Z → Ch2Matrix I

def ch2Quadratic {I : Type} [Fintype I] (A : Ch2Matrix I)
    (v : TemporalAmplitude I) : ℂ :=
  ∑ i, ∑ j, star (v i) * A i j * v j

def ch2Trace {I : Type} [Fintype I] (A : Ch2Matrix I) : ℝ := ∑ i, (A i i).re

def ch2DensityWeight {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2Density Z I) : ℝ := ∑ z, ch2Trace (ρ z)

/-- 一般の有限ブロック混合状態。許容部分空間への支持は別条件。 -/
structure Ch2HybridState (Z I : Type) [Fintype Z] [Fintype I] where
  entries : Ch2Density Z I
  hermitian : ∀ z i j, star (entries z j i) = entries z i j
  positive : ∀ z v, 0 ≤ (ch2Quadratic (entries z) v).re
  normalized : ch2DensityWeight entries = 1

def Ch2DensitySupported {Z I : Type} (allowed : Z → I → Prop) (ρ : Ch2Density Z I) : Prop :=
  ∀ z i j, (¬ allowed z i ∨ ¬ allowed z j) → ρ z i j = 0

def Ch2PhysicalState {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) :=
  {ρ : Ch2HybridState Z I // Ch2DensitySupported allowed ρ.entries}

/-- 外積による一つの内部ブロックの構成。 -/
def ch2Outer {I : Type} (u : TemporalAmplitude I) : Ch2Matrix I :=
  fun i j => u i * star (u j)

theorem ch2_mul_star_self (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm a (star a), Complex.sq_norm, Complex.star_def]
  exact Complex.normSq_eq_conj_mul_self.symm

theorem ch2_outer_hermitian {I : Type} (u : TemporalAmplitude I) (i j : I) :
    star (ch2Outer u j i) = ch2Outer u i j := by
  simp [ch2Outer, star_mul]

theorem ch2_outer_trace {I : Type} [Fintype I]
    (u : TemporalAmplitude I) :
    ch2Trace (ch2Outer u) = totalWeight u := by
  unfold ch2Trace totalWeight
  apply Finset.sum_congr rfl
  intro i _
  change (u i * star (u i)).re = ‖u i‖ ^ 2
  rw [ch2_mul_star_self, Complex.ofReal_re]

theorem ch2_outer_quadratic {I : Type} [Fintype I] (u v : TemporalAmplitude I) :
    ch2Quadratic (ch2Outer u) v = temporalInner v u * star (temporalInner v u) := by
  unfold ch2Quadratic ch2Outer temporalInner
  have hs : star (∑ i, star (v i) * u i) = ∑ i, star (u i) * v i := by
    simp [star_sum, star_mul]
  rw [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ch2_outer_positive {I : Type} [Fintype I]
    (u v : TemporalAmplitude I) :
    0 ≤ (ch2Quadratic (ch2Outer u) v).re := by
  rw [ch2_outer_quadratic, ch2_mul_star_self,
    Complex.ofReal_re]
  exact sq_nonneg ‖temporalInner v u‖

def ch2AmplitudeDensity {Z I : Type} (u : Ch2BlockAmplitude Z I) : Ch2Density Z I :=
  fun z => ch2Outer (u z)

theorem ch2_amplitudeDensity_weight {Z I : Type} [Fintype Z] [Fintype I]
    (u : Ch2BlockAmplitude Z I) :
    ch2DensityWeight (ch2AmplitudeDensity u) = ch2TotalWeight u := by
  unfold ch2DensityWeight ch2TotalWeight
  apply Finset.sum_congr rfl
  intro z _
  exact ch2_outer_trace (u z)

theorem ch2_amplitudeDensity_supported {Z I : Type}
    (allowed : Z → I → Prop) (u : Ch2BlockAmplitude Z I)
    (hu : ∀ z i, ¬ allowed z i → u z i = 0) :
    Ch2DensitySupported allowed (ch2AmplitudeDensity u) := by
  intro z i j h
  rcases h with hi | hj
  · simp [ch2AmplitudeDensity, ch2Outer, hu z i hi]
  · simp [ch2AmplitudeDensity, ch2Outer, hu z j hj]

/-- 各ブロックが階数1以下の場合の構成。一般の混合状態をこれに限定しない。 -/
def ch2StateOfAmplitude {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (u : Ch2BlockAmplitude Z I)
    (hu : Ch2AmplitudePhysical allowed u) : Ch2PhysicalState allowed :=
  ⟨{ entries := ch2AmplitudeDensity u
     hermitian := fun z => ch2_outer_hermitian (u z)
     positive := fun z => ch2_outer_positive (u z)
     normalized := (ch2_amplitudeDensity_weight u).trans hu.1 },
    ch2_amplitudeDensity_supported allowed u hu.2⟩

/-! ## 2.4　古典的周辺確率・物理的状態の存在 -/

/-- 対角成分は時間モードの同時ラベル統計。異なる z の干渉項はない。 -/
def ch2JointProbability {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) (i : I) : ℝ := (ρ.entries z i i).re

def ch2SpatialProbability {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) : ℝ := ch2Trace (ρ.entries z)

theorem ch2_quadratic_basis {I : Type} [Fintype I] (A : Ch2Matrix I) (i : I) :
    ch2Quadratic A (basisAmplitude i) = A i i := by
  classical
  have h : ∀ j, (∑ k, star (basisAmplitude i j) * A j k * basisAmplitude i k) =
      star (basisAmplitude i j) * A j i := by
    intro j
    calc
      _ = ∑ k : I, (if k = i then star (basisAmplitude i j) * A j i else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = i <;> simp [basisAmplitude, hk]
      _ = _ := by simp
  unfold ch2Quadratic
  simp_rw [h]
  calc
    _ = ∑ j : I, (if j = i then A i i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [basisAmplitude, hj]
    _ = _ := by simp

theorem ch2_joint_nonneg {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) (i : I) : 0 ≤ ch2JointProbability ρ z i := by
  have h := ρ.positive z (basisAmplitude i)
  rw [ch2_quadratic_basis] at h
  exact h

theorem ch2_spatial_sum_modes {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) :
    ch2SpatialProbability ρ z = ∑ i, ch2JointProbability ρ z i := rfl

theorem ch2_spatial_nonneg {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) : 0 ≤ ch2SpatialProbability ρ z := by
  rw [ch2_spatial_sum_modes]
  exact Finset.sum_nonneg (fun i _ => ch2_joint_nonneg ρ z i)

theorem ch2_spatial_normalized {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) : (∑ z, ch2SpatialProbability ρ z) = 1 := ρ.normalized

theorem ch2_joint_normalized {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) : (∑ z, ∑ i, ch2JointProbability ρ z i) = 1 := by
  simp_rw [← ch2_spatial_sum_modes]
  exact ch2_spatial_normalized ρ

theorem ch2_spatial_le_one {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) : ch2SpatialProbability ρ z ≤ 1 := by
  classical
  rw [← ch2_spatial_normalized ρ]
  exact Finset.single_le_sum (fun j _ => ch2_spatial_nonneg ρ j) (Finset.mem_univ z)

theorem ch2_joint_le_spatial {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) (i : I) :
    ch2JointProbability ρ z i ≤ ch2SpatialProbability ρ z := by
  classical
  rw [ch2_spatial_sum_modes]
  exact Finset.single_le_sum (fun j _ => ch2_joint_nonneg ρ z j) (Finset.mem_univ i)

theorem ch2_forbidden_probability {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (ρ : Ch2PhysicalState allowed) (z : Z) (i : I)
    (hi : ¬ allowed z i) : ch2JointProbability ρ.val z i = 0 := by
  simp [ch2JointProbability, ρ.property z i i (Or.inl hi)]

theorem ch2_physical_exists_iff {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) : Nonempty (Ch2PhysicalState allowed) ↔ ∃ z i, allowed z i := by
  classical
  constructor
  · rintro ⟨ρ⟩
    by_contra hn
    have hz : ∀ z i, ch2JointProbability ρ.val z i = 0 := by
      intro z i
      exact ch2_forbidden_probability allowed ρ z i (fun ha => hn ⟨z, i, ha⟩)
    have h := ch2_joint_normalized ρ.val
    simp [hz] at h
  · rintro ⟨z, i, ha⟩
    exact ⟨ch2StateOfAmplitude allowed (ch2BasisBlock z i)
      (ch2_basisBlock_physical allowed z i ha)⟩

/-- 古典ラベルが観測されたときの時間モードの条件付き確率。
    z の確率が正のときのみ物理的な条件付き分布として解釈する。 -/
def ch2ConditionalMode {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) (i : I) : ℝ :=
  ch2JointProbability ρ z i / ch2SpatialProbability ρ z

theorem ch2_conditional_normalized {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) (hz : 0 < ch2SpatialProbability ρ z) :
    (∑ i, ch2ConditionalMode ρ z i) = 1 := by
  unfold ch2ConditionalMode
  rw [← Finset.sum_div, ← ch2_spatial_sum_modes, div_self (ne_of_gt hz)]

theorem ch2_conditional_bounds {Z I : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (z : Z) (i : I) (hz : 0 < ch2SpatialProbability ρ z) :
    0 ≤ ch2ConditionalMode ρ z i ∧ ch2ConditionalMode ρ z i ≤ 1 := by
  unfold ch2ConditionalMode
  exact ⟨div_nonneg (ch2_joint_nonneg ρ z i) hz.le,
    (div_le_iff₀ hz).2 (by simpa using ch2_joint_le_spatial ρ z i)⟩

/-! ## 2.5　確率的混合と凸性

密度行列の凸結合であり、古典的ラベル間の振幅の重ね合わせではない。
-/

def ch2MixMatrix {I : Type} (r : ℝ) (A B : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => (r : ℂ) * A i j + ((1 - r : ℝ) : ℂ) * B i j

theorem ch2_mix_hermitian {I : Type} (r : ℝ) (A B : Ch2Matrix I)
    (hA : ∀ i j, star (A j i) = A i j) (hB : ∀ i j, star (B j i) = B i j)
    (i j : I) : star (ch2MixMatrix r A B j i) = ch2MixMatrix r A B i j := by
  simp [ch2MixMatrix, star_add, star_mul, hA, hB, mul_comm]

theorem ch2_mix_quadratic {I : Type} [Fintype I] (r : ℝ) (A B : Ch2Matrix I)
    (v : TemporalAmplitude I) :
    ch2Quadratic (ch2MixMatrix r A B) v =
      (r : ℂ) * ch2Quadratic A v + ((1-r : ℝ) : ℂ) * ch2Quadratic B v := by
  unfold ch2Quadratic
  calc
    _ = ∑ i, ∑ j, ((r : ℂ) * (star (v i) * A i j * v j) +
        ((1-r : ℝ) : ℂ) * (star (v i) * B i j * v j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold ch2MixMatrix
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem ch2_mix_positive {I : Type} [Fintype I] (r : ℝ) (A B : Ch2Matrix I)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : ∀ v, 0 ≤ (ch2Quadratic A v).re) (hB : ∀ v, 0 ≤ (ch2Quadratic B v).re)
    (v : TemporalAmplitude I) : 0 ≤ (ch2Quadratic (ch2MixMatrix r A B) v).re := by
  rw [ch2_mix_quadratic]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact add_nonneg (mul_nonneg hr0 (hA v)) (mul_nonneg (sub_nonneg.mpr hr1) (hB v))

theorem ch2_mix_trace {I : Type} [Fintype I] (r : ℝ) (A B : Ch2Matrix I) :
    ch2Trace (ch2MixMatrix r A B) = r * ch2Trace A + (1-r) * ch2Trace B := by
  simp only [ch2Trace, ch2MixMatrix, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_add_distrib, Finset.mul_sum]

def ch2MixState {Z I : Type} [Fintype Z] [Fintype I] (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ρ σ : Ch2HybridState Z I) : Ch2HybridState Z I where
  entries := fun z => ch2MixMatrix r (ρ.entries z) (σ.entries z)
  hermitian := fun z => ch2_mix_hermitian r _ _ (ρ.hermitian z) (σ.hermitian z)
  positive := fun z => ch2_mix_positive r _ _ hr0 hr1 (ρ.positive z) (σ.positive z)
  normalized := by
    change (∑ z, ch2Trace (ch2MixMatrix r (ρ.entries z) (σ.entries z))) = 1
    simp_rw [ch2_mix_trace]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change r * ch2DensityWeight ρ.entries + (1-r) * ch2DensityWeight σ.entries = 1
    rw [ρ.normalized, σ.normalized]
    ring

def ch2MixPhysical {Z I : Type} [Fintype Z] [Fintype I] (allowed : Z → I → Prop)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ρ σ : Ch2PhysicalState allowed) :
    Ch2PhysicalState allowed := by
  refine ⟨ch2MixState r hr0 hr1 ρ.val σ.val, ?_⟩
  intro z i j h
  change ch2MixMatrix r (ρ.val.entries z) (σ.val.entries z) i j = 0
  simp [ch2MixMatrix, ρ.property z i j h, σ.property z i j h]

theorem ch2_mix_spatial_probability {Z I : Type} [Fintype Z] [Fintype I]
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ρ σ : Ch2HybridState Z I) (z : Z) :
    ch2SpatialProbability (ch2MixState r hr0 hr1 ρ σ) z =
      r * ch2SpatialProbability ρ z + (1-r) * ch2SpatialProbability σ z :=
  ch2_mix_trace r _ _

/-! ## 2.6　時間側の位相変換と制約保存

時間側の位相変換は具体的な許容変換の候補であり、一般の局所相互作用の構成ではない。
-/

def ch2Rephase {Z I : Type} (s : Z → I → ℂ) (u : Ch2BlockAmplitude Z I) :
    Ch2BlockAmplitude Z I := fun z i => s z i * u z i

theorem ch2_rephase_bornWeight {Z I : Type} (s : Z → I → ℂ)
    (hs : ∀ z i, ‖s z i‖ = 1) (u : Ch2BlockAmplitude Z I) (z : Z) (i : I) :
    bornWeight (ch2Rephase s u z) i = bornWeight (u z) i := by
  simp [bornWeight, ch2Rephase, norm_mul, hs z i]

theorem ch2_rephase_blockWeight {Z I : Type} [Fintype I] (s : Z → I → ℂ)
    (hs : ∀ z i, ‖s z i‖ = 1) (u : Ch2BlockAmplitude Z I) (z : Z) :
    ch2BlockWeight (ch2Rephase s u) z = ch2BlockWeight u z := by
  unfold ch2BlockWeight totalWeight
  apply Finset.sum_congr rfl
  intro i _
  exact ch2_rephase_bornWeight s hs u z i

theorem ch2_rephase_physical {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1)
    (u : Ch2BlockAmplitude Z I) (hu : Ch2AmplitudePhysical allowed u) :
    Ch2AmplitudePhysical allowed (ch2Rephase s u) := by
  constructor
  · unfold ch2TotalWeight
    simp_rw [ch2_rephase_blockWeight s hs u]
    exact hu.1
  · intro z i h
    simp [ch2Rephase, hu.2 z i h]

theorem ch2_rephase_outer {Z I : Type} (s : Z → I → ℂ)
    (u : Ch2BlockAmplitude Z I) (z : Z) (i j : I) :
    ch2AmplitudeDensity (ch2Rephase s u) z i j =
      s z i * star (s z j) * ch2AmplitudeDensity u z i j := by
  simp only [ch2AmplitudeDensity, ch2Outer, ch2Rephase, star_mul]
  ring

/-- 第一章の位相候補が有限ブロックの規格化と自由質量殻支持を保存する。 -/
theorem ch2_temporalCharacter_physical {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (L : Ch2Labels Z I) (dT : Vec3)
    (u : Ch2BlockAmplitude Z I) (hu : Ch2AmplitudePhysical (ch2Allowed b L) u) :
    Ch2AmplitudePhysical (ch2Allowed b L)
      (fun z => temporalRotate b L.energy dT (u z)) := by
  exact ch2_rephase_physical (ch2Allowed b L)
    (fun _ i => temporalCharacter b (L.energy i) dT)
    (fun _ i => temporalCharacter_norm b (L.energy i) dT) u hu

/-- 任意の混合ブロックに対する対角ユニタリ共役の成分表示。 -/
def ch2RephaseMatrix {I : Type} (s : I → ℂ) (A : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => s i * A i j * star (s j)

theorem ch2_rephaseMatrix_hermitian {I : Type} (s : I → ℂ) (A : Ch2Matrix I)
    (hA : ∀ i j, star (A j i) = A i j) (i j : I) :
    star (ch2RephaseMatrix s A j i) = ch2RephaseMatrix s A i j := by
  simp only [ch2RephaseMatrix, star_mul, star_star, hA]
  ring

theorem ch2_rephaseMatrix_quadratic {I : Type} [Fintype I] (s : I → ℂ)
    (A : Ch2Matrix I) (v : TemporalAmplitude I) :
    ch2Quadratic (ch2RephaseMatrix s A) v =
      ch2Quadratic A (fun i => star (s i) * v i) := by
  unfold ch2Quadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [ch2RephaseMatrix, star_mul, star_star]
  ring

theorem ch2_rephaseMatrix_diagonal {I : Type} (s : I → ℂ) (A : Ch2Matrix I)
    (hs : ∀ i, ‖s i‖ = 1) (i : I) : ch2RephaseMatrix s A i i = A i i := by
  calc
    _ = (s i * star (s i)) * A i i := by unfold ch2RephaseMatrix; ring
    _ = _ := by rw [ch2_mul_star_self, hs i]; simp

theorem ch2_rephaseMatrix_trace {I : Type} [Fintype I] (s : I → ℂ)
    (A : Ch2Matrix I) (hs : ∀ i, ‖s i‖ = 1) :
    ch2Trace (ch2RephaseMatrix s A) = ch2Trace A := by
  unfold ch2Trace
  simp_rw [ch2_rephaseMatrix_diagonal s A hs]

def ch2RephaseState {Z I : Type} [Fintype Z] [Fintype I]
    (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1)
    (ρ : Ch2HybridState Z I) : Ch2HybridState Z I where
  entries := fun z => ch2RephaseMatrix (s z) (ρ.entries z)
  hermitian := fun z => ch2_rephaseMatrix_hermitian (s z) (ρ.entries z) (ρ.hermitian z)
  positive := by
    intro z v
    rw [ch2_rephaseMatrix_quadratic]
    exact ρ.positive z (fun i => star (s z i) * v i)
  normalized := by
    change (∑ z, ch2Trace (ch2RephaseMatrix (s z) (ρ.entries z))) = 1
    calc
      _ = ∑ z, ch2Trace (ρ.entries z) := by
        apply Finset.sum_congr rfl
        intro z _
        exact ch2_rephaseMatrix_trace (s z) (ρ.entries z) (hs z)
      _ = 1 := ρ.normalized

def ch2RephasePhysical {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1)
    (ρ : Ch2PhysicalState allowed) : Ch2PhysicalState allowed := by
  refine ⟨ch2RephaseState s hs ρ.val, ?_⟩
  intro z i j h
  change ch2RephaseMatrix (s z) (ρ.val.entries z) i j = 0
  simp [ch2RephaseMatrix, ρ.property z i j h]

theorem ch2_rephaseState_spatial {Z I : Type} [Fintype Z] [Fintype I]
    (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1) (ρ : Ch2HybridState Z I) (z : Z) :
    ch2SpatialProbability (ch2RephaseState s hs ρ) z = ch2SpatialProbability ρ z :=
  ch2_rephaseMatrix_trace (s z) (ρ.entries z) (hs z)

theorem ch2_rephaseState_joint {Z I : Type} [Fintype Z] [Fintype I]
    (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1) (ρ : Ch2HybridState Z I)
    (z : Z) (i : I) :
    ch2JointProbability (ch2RephaseState s hs ρ) z i = ch2JointProbability ρ z i := by
  change (ch2RephaseMatrix (s z) (ρ.entries z) i i).re = (ρ.entries z i i).re
  rw [ch2_rephaseMatrix_diagonal (s z) (ρ.entries z) (hs z) i]

/-! ## 2.7　自由質量殻上の非自明な内部コヒーレンスの具体例

古典ラベルは Unit（固定位置・固定運動量）。時間側だけ二つの直交モード。
E と -E は同じ自由質量殻にある。正エネルギーの共通時計枝はここでは未選択。
この例は物理的な相互作用・空間干渉・時計の存在の証明ではない。
-/

def ch2PairLabels (p : SpatialMomenta) (E : EnergyVector) : Ch2Labels Unit (Fin 2) where
  position := fun _ => 0
  momentum := fun _ => p
  energy := fun i => if i = 0 then E else -E

def ch2PairAmplitude : Ch2BlockAmplitude Unit (Fin 2) :=
  fun _ i => if i = 0 then ((3/5 : ℝ) : ℂ) else ((4/5 : ℝ) : ℂ)

def ch2PairSign : Unit → Fin 2 → ℂ := fun _ i => if i = 0 then 1 else -1

theorem ch2_pairSign_norm (z : Unit) (i : Fin 2) : ‖ch2PairSign z i‖ = 1 := by
  fin_cases i <;> norm_num [ch2PairSign]

theorem ch2_pairAmplitude_normalized : ch2TotalWeight ch2PairAmplitude = 1 := by
  norm_num [ch2TotalWeight, ch2BlockWeight, totalWeight, bornWeight,
    ch2PairAmplitude, Fin.sum_univ_two, Complex.norm_real]

theorem ch2_pair_allowed (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector)
    (hs : onFreeMassShell b p E) (z : Unit) (i : Fin 2) :
    ch2Allowed b (ch2PairLabels p E) z i := by
  by_cases h : i = 0
  · simpa [ch2Allowed, ch2PairLabels, h] using hs
  · simpa [ch2Allowed, ch2PairLabels, h] using shell_energy_sign_symmetry b p E hs

theorem ch2_pair_physical (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector)
    (hs : onFreeMassShell b p E) : Ch2AmplitudePhysical (ch2Allowed b (ch2PairLabels p E))
      ch2PairAmplitude := by
  refine ⟨ch2_pairAmplitude_normalized, ?_⟩
  intro z i hn
  exact (hn (ch2_pair_allowed b p E hs z i)).elim

theorem ch2_pair_energy_distinct (b : ModelParameters) (p : SpatialMomenta)
    (E : EnergyVector) (hm : b.massParameter ≠ 0) (hs : onFreeMassShell b p E) : E ≠ -E := by
  intro h
  have h0 : E = 0 := by
    funext i
    have hi := congrFun h i
    change E i = -E i at hi
    change E i = 0
    linarith
  have hp := shell_energy_squared_pos b p E hm hs
  rw [h0] at hp
  simp [normSquared] at hp

theorem ch2_pair_coherence_before :
    (ch2AmplitudeDensity ch2PairAmplitude () 0 1).re = 12/25 := by
  norm_num [ch2AmplitudeDensity, ch2Outer, ch2PairAmplitude, Complex.mul_re, Complex.star_def]

theorem ch2_pair_coherence_after :
    (ch2AmplitudeDensity (ch2Rephase ch2PairSign ch2PairAmplitude) () 0 1).re = -(12/25) := by
  norm_num [ch2AmplitudeDensity, ch2Outer, ch2PairAmplitude, ch2Rephase, ch2PairSign,
    Complex.mul_re, Complex.mul_im, Complex.star_def]

/-- 同じ古典ラベルの確率・同じ全モード確率を保ちながら内部コヒーレンスが変化。
    自由質量殻を保つ候補操作が非自明であるという有限例。 -/
theorem ch2_pair_nontrivial (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector)
    (hs : onFreeMassShell b p E) :
    Ch2AmplitudePhysical (ch2Allowed b (ch2PairLabels p E)) ch2PairAmplitude ∧
    Ch2AmplitudePhysical (ch2Allowed b (ch2PairLabels p E))
      (ch2Rephase ch2PairSign ch2PairAmplitude) ∧
    (∀ z i, bornWeight (ch2Rephase ch2PairSign ch2PairAmplitude z) i =
      bornWeight (ch2PairAmplitude z) i) ∧
    (ch2AmplitudeDensity ch2PairAmplitude () 0 1).re ≠
      (ch2AmplitudeDensity (ch2Rephase ch2PairSign ch2PairAmplitude) () 0 1).re := by
  refine ⟨ch2_pair_physical b p E hs,
    ch2_rephase_physical _ ch2PairSign ch2_pairSign_norm _ (ch2_pair_physical b p E hs),
    ch2_rephase_bornWeight ch2PairSign ch2_pairSign_norm ch2PairAmplitude, ?_⟩
  rw [ch2_pair_coherence_before, ch2_pair_coherence_after]
  norm_num

/-! ## 2.8　後続章の証明目標と本章の統合

非自明な相互作用族を独立に指定し、全ての操作が物理状態を保つことを要求する。
単に制約を保つ操作と定義して循環的に証明したことにはしない。
保存量・局所性・操作の実装は第五章以降。ここでは未証明の仕様とする。
-/

def Ch2InteractionGoal {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (ops : Set (Ch2HybridState Z I → Ch2HybridState Z I)) : Prop :=
  (∃ U ∈ ops, ∃ ρ : Ch2HybridState Z I, Ch2DensitySupported allowed ρ.entries ∧
      (U ρ).entries ≠ ρ.entries) ∧
  (∀ U ∈ ops, ∀ ρ : Ch2HybridState Z I, Ch2DensitySupported allowed ρ.entries →
      Ch2DensitySupported allowed (U ρ).entries)

/-- 有限模型における状態存在・混合状態の物理的確率の統合。
    T01 の状態構成部分のみを保証する。A01 の力学的接続は未決。 -/
theorem ch02_state_certificate {Z I : Type} [Fintype Z] [Fintype I]
    (allowed : Z → I → Prop) (ha : ∃ z i, allowed z i) :
    Nonempty (Ch2PhysicalState allowed) ∧
    (∀ ρ : Ch2PhysicalState allowed, (∑ z, ∑ i, ch2JointProbability ρ.val z i) = 1) ∧
    (∀ ρ : Ch2PhysicalState allowed, ∀ z i, 0 ≤ ch2JointProbability ρ.val z i) ∧
    (∀ ρ : Ch2PhysicalState allowed, ∀ z i, ¬ allowed z i →
      ch2JointProbability ρ.val z i = 0) := by
  exact ⟨(ch2_physical_exists_iff allowed).mpr ha,
    fun ρ => ch2_joint_normalized ρ.val,
    fun ρ => ch2_joint_nonneg ρ.val,
    ch2_forbidden_probability allowed⟩

/-! ## 2.9　公理依存監査

以下は実行時の監査命令。物理的入力 F1–F4・B1–B4 は型・定義・引数にも現れる。
独自の公理宣言や証明穴を追加しない。コンパイル結果はユーザーの環境で確認する。
-/

#print axioms ch2_allowed_iff
#print axioms ch2_totalWeight_zero_iff
#print axioms ch2_amplitude_exists_iff
#print axioms ch2_outer_hermitian
#print axioms ch2_outer_trace
#print axioms ch2_outer_quadratic
#print axioms ch2_outer_positive
#print axioms ch2StateOfAmplitude
#print axioms ch2_physical_exists_iff
#print axioms ch2_joint_normalized
#print axioms ch2_conditional_normalized
#print axioms ch2_conditional_bounds
#print axioms ch2MixPhysical
#print axioms ch2_mix_spatial_probability
#print axioms ch2_rephase_physical
#print axioms ch2_temporalCharacter_physical
#print axioms ch2RephasePhysical
#print axioms ch2_rephaseState_spatial
#print axioms ch2_rephaseState_joint
#print axioms ch2_pair_energy_distinct
#print axioms ch2_pair_nontrivial
#print axioms ch02_state_certificate

end TemporalReconstruction
