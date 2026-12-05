module

public import PhaseSpace.Ch04_Temporal

/-!
# 第二部　時間的構造と古典時計の構成
# 第五章　質量殻・保存則・相互作用による状態変化
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応する Mathlib を想定。実コンパイル未確認。
実行：lake build +PhaseSpace.Ch05_ConstrainedDynamics

### 継承する仮定
F1–F4, B1–B4, G1–G3 は先行章の区分に従う。周期性は候補模型に限る。
古典空間ラベル間の振幅の重ね合わせ、空間CCR、外部古典時間は導入しない。

### 本章の構成条件（第五章で新たに明示するもの）
D1. 有限自由チャネルの制約は第一章の自由質量殻の対角作用で表す。
D2. 保存量候補 q は実数値の対角観測量。保存を要求する全共役量を指定する。
    個々の部分系の共役量が全て保存されるとは仮定しない。
D3. 候補相互作用は内部モードに作用する複素線形写像。内積保存・可逆性・
    制約保存・全保存量との可換性を独立に検査する。
    これらから現実の相互作用の形や局所性が導出されるとは主張しない。
D4. 二体系の例では二つの区別可能な時間側部分系を導入し、複合振幅を許す。
    自由チャネル間の遷移として扱い、相互作用中の質量殻は仮定しない。

### 証明範囲
対角制約の核と支持条件、質量殻と規格化された状態の同時整合、
行列要素の選択則と対角保存量との可換性、内積保存写像による期待値保存、
物理的ブロック振幅の変換と混合状態への部分的な拡張、
二つの自由チャネルにおける可逆な非自明遷移・共役量の移動・非積状態、
静的な多生成子の順序独立性と交換子の同値性（有限代数）。
保存則だけでは相互作用は一意に定まらない。

全保存量の指定、複合系の量子構造、遷移振幅の数値は物理的構成条件である。
一般の混合状態のユニタリ共役、連続相互作用Hamiltonian、散乱の局所性・
因果性、相互作用中の正エネルギー性、多時間微分接続の可積分性、
時計の実在的な較正は本章では証明しない。
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 5.1　対角制約と物理状態の核 -/

/-- 対角観測量または対角制約の作用。 -/
def ch5DiagonalAction {I : Type} (q : I → ℝ) (u : TemporalAmplitude I) :
    TemporalAmplitude I := fun i => (q i : ℂ) * u i

theorem ch5_diagonal_kernel_iff {I : Type} (q : I → ℝ) (u : TemporalAmplitude I) :
    ch5DiagonalAction q u = 0 ↔ ∀ i, q i ≠ 0 → u i = 0 := by
  constructor
  · intro h i hi
    have he := congrFun h i
    change (q i : ℂ) * u i = 0 at he
    have hq : (q i : ℂ) ≠ 0 := by exact_mod_cast hi
    exact (mul_eq_zero.mp he).resolve_left hq
  · intro h
    funext i
    change (q i : ℂ) * u i = 0
    by_cases hi : q i = 0
    · simp [hi]
    · rw [h i hi, mul_zero]

def ch5ShellValue {Z I : Type} (b : ModelParameters) (L : Ch2Labels Z I)
    (z : Z) (i : I) : ℝ := freeMassConstraint b (L.momentum z) (L.energy i)

theorem ch5_shell_value_iff {Z I : Type} (b : ModelParameters) (L : Ch2Labels Z I)
    (z : Z) (i : I) : ch5ShellValue b L z i = 0 ↔ ch2Allowed b L z i := Iff.rfl

theorem ch5_physical_kernel_iff {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (L : Ch2Labels Z I) (u : Ch2BlockAmplitude Z I) :
    Ch2AmplitudePhysical (ch2Allowed b L) u ↔
      ch2TotalWeight u = 1 ∧ ∀ z, ch5DiagonalAction (ch5ShellValue b L z) (u z) = 0 := by
  constructor
  · intro h
    refine ⟨h.1, fun z => (ch5_diagonal_kernel_iff _ _).mpr ?_⟩
    intro i hi
    exact h.2 z i (fun ha => hi ((ch5_shell_value_iff b L z i).mpr ha))
  · intro h
    refine ⟨h.1, ?_⟩
    intro z i hi
    exact (ch5_diagonal_kernel_iff _ _).mp (h.2 z) i
      (fun he => hi ((ch5_shell_value_iff b L z i).mp he))

theorem ch5_normalized_kernel_exists_iff {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (L : Ch2Labels Z I) :
    (∃ u : Ch2BlockAmplitude Z I, ch2TotalWeight u = 1 ∧
      ∀ z, ch5DiagonalAction (ch5ShellValue b L z) (u z) = 0) ↔
    ∃ z i, ch2Allowed b L z i := by
  constructor
  · rintro ⟨u, hu⟩
    exact (ch2_amplitude_exists_iff (ch2Allowed b L)).mp
      ⟨u, (ch5_physical_kernel_iff b L u).mpr hu⟩
  · intro h
    obtain ⟨u, hu⟩ := (ch2_amplitude_exists_iff (ch2Allowed b L)).mpr h
    exact ⟨u, (ch5_physical_kernel_iff b L u).mp hu⟩

/-! ## 5.2　選択則と保存量
行列を物理的な相互作用として採用することは別条件である。
行列の列 j は入力モード、行 i は出力モード。 -/

def ch5Apply {I : Type} [Fintype I] (A : Ch2Matrix I) (u : TemporalAmplitude I) :
    TemporalAmplitude I := fun i => ∑ j, A i j * u j

def ch5ApplyLinear {I : Type} [Fintype I] (A : Ch2Matrix I) :
    TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I where
  toFun := ch5Apply A
  map_add' := by
    intro u v
    funext i
    simp only [ch5Apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a u
    funext i
    change (∑ j, A i j * (a * u j)) = a * (∑ j, A i j * u j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- 保存する値が異なるモード間の行列要素は零。 -/
def Ch5Selection {I : Type} (q : I → ℝ) (A : Ch2Matrix I) : Prop :=
  ∀ i j, q i ≠ q j → A i j = 0

theorem ch5_selection_commutes {I : Type} [Fintype I] (q : I → ℝ)
    (A : Ch2Matrix I) (h : Ch5Selection q A) (u : TemporalAmplitude I) :
    ch5DiagonalAction q (ch5Apply A u) = ch5Apply A (ch5DiagonalAction q u) := by
  funext i
  change (q i : ℂ) * (∑ j, A i j * u j) = ∑ j, A i j * ((q j : ℂ) * u j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : q i = q j
  · rw [he]
    ring
  · rw [h i j he]
    simp

theorem ch5_apply_basis {I : Type} [Fintype I] (A : Ch2Matrix I) (i j : I) :
    ch5Apply A (basisAmplitude j) i = A i j := by
  classical
  unfold ch5Apply
  calc
    _ = ∑ k : I, (if k = j then A i j else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = j <;> simp [basisAmplitude, hk]
    _ = _ := by simp

theorem ch5_apply_diagonal_basis {I : Type} [Fintype I] (q : I → ℝ)
    (A : Ch2Matrix I) (i j : I) :
    ch5Apply A (ch5DiagonalAction q (basisAmplitude j)) i = A i j * (q j : ℂ) := by
  classical
  unfold ch5Apply
  calc
    _ = ∑ k : I, (if k = j then A i j * (q j : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = j <;> simp [ch5DiagonalAction, basisAmplitude, hk]
    _ = _ := by simp

theorem ch5_commutes_selection {I : Type} [Fintype I] (q : I → ℝ)
    (A : Ch2Matrix I)
    (h : ∀ u, ch5DiagonalAction q (ch5Apply A u) = ch5Apply A (ch5DiagonalAction q u)) :
    Ch5Selection q A := by
  intro i j hij
  have he := congrFun (h (basisAmplitude j)) i
  change (q i : ℂ) * ch5Apply A (basisAmplitude j) i =
    ch5Apply A (ch5DiagonalAction q (basisAmplitude j)) i at he
  rw [ch5_apply_basis, ch5_apply_diagonal_basis] at he
  have hprod : ((q i : ℂ) - (q j : ℂ)) * A i j = 0 := by
    linear_combination he
  have hc : (q i : ℂ) ≠ (q j : ℂ) := by exact_mod_cast hij
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hc)

theorem ch5_selection_iff_commutes {I : Type} [Fintype I] (q : I → ℝ)
    (A : Ch2Matrix I) : Ch5Selection q A ↔
      ∀ u, ch5DiagonalAction q (ch5Apply A u) = ch5Apply A (ch5DiagonalAction q u) :=
  ⟨fun h u => ch5_selection_commutes q A h u, ch5_commutes_selection q A⟩

/-- 第四章の三成分の候補共役量を同時に保存する行列の選択則。 -/
theorem ch5_vector_selection {I : Type} (E : I → EnergyVector) (A : Ch2Matrix I)
    (h : ∀ a : TemporalIndex, Ch5Selection (fun i => E i a) A) :
    ∀ i j, E i ≠ E j → A i j = 0 := by
  intro i j hij
  by_contra hn
  apply hij
  funext a
  by_contra ha
  exact hn (h a i j ha)

/-! ## 5.3　内積保存・可逆性・全保存量・質量殻の同時整合 -/

/-- ℓ² 内積を保存すること。既定の関数型ノルムとは区別する。 -/
def Ch5InnerPreserving {I : Type} [Fintype I]
    (U : TemporalAmplitude I → TemporalAmplitude I) : Prop :=
  ∀ u v, temporalInner (U u) (U v) = temporalInner u v

theorem ch5_innerPreserving_weight {I : Type} [Fintype I]
    (U : TemporalAmplitude I → TemporalAmplitude I) (hU : Ch5InnerPreserving U)
    (u : TemporalAmplitude I) : totalWeight (U u) = totalWeight u := by
  have h := hU u u
  rw [temporalInner_self, temporalInner_self] at h
  exact_mod_cast h

theorem ch5_innerPreserving_injective {I : Type} [Fintype I]
    (U : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (hU : Ch5InnerPreserving U) :
    Function.Injective U := by
  intro u v h
  have hz : U (u-v) = 0 := by rw [map_sub, h, sub_self]
  have hw := ch5_innerPreserving_weight U hU (u-v)
  rw [hz] at hw
  have h0 : totalWeight (0 : TemporalAmplitude I) = 0 := by simp [totalWeight, bornWeight]
  rw [h0] at hw
  exact sub_eq_zero.mp ((totalWeight_eq_zero_iff _).mp hw.symm)

/-- 対角観測量の期待値。内積は第一章の有限 ℓ² 内積。 -/
def ch5Expectation {I : Type} [Fintype I] (q : I → ℝ) (u : TemporalAmplitude I) : ℝ :=
  (temporalInner u (ch5DiagonalAction q u)).re

theorem ch5_expectation_formula {I : Type} [Fintype I] (q : I → ℝ)
    (u : TemporalAmplitude I) : ch5Expectation q u = ∑ i, q i * bornWeight u i := by
  have he : temporalInner u (ch5DiagonalAction q u) =
      ((∑ i, q i * bornWeight u i : ℝ) : ℂ) := by
    unfold temporalInner
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change star (u i) * ((q i : ℂ) * u i) = ((q i * bornWeight u i : ℝ) : ℂ)
    calc
      _ = (q i : ℂ) * (u i * star (u i)) := by ring
      _ = _ := by
        rw [ch2_mul_star_self] <;> simp only [bornWeight, Complex.ofReal_mul]
  unfold ch5Expectation
  rw [he, Complex.ofReal_re]

theorem ch5_expectation_preserved {I : Type} [Fintype I] (q : I → ℝ)
    (U : TemporalAmplitude I → TemporalAmplitude I) (hU : Ch5InnerPreserving U)
    (hc : ∀ u, ch5DiagonalAction q (U u) = U (ch5DiagonalAction q u))
    (u : TemporalAmplitude I) : ch5Expectation q (U u) = ch5Expectation q u := by
  unfold ch5Expectation
  rw [hc, hU]

theorem ch5_matrix_expectation_preserved {I : Type} [Fintype I] (q : I → ℝ)
    (A : Ch2Matrix I) (hU : Ch5InnerPreserving (ch5Apply A)) (hs : Ch5Selection q A)
    (u : TemporalAmplitude I) : ch5Expectation q (ch5Apply A u) = ch5Expectation q u :=
  ch5_expectation_preserved q (ch5Apply A) hU (ch5_selection_commutes q A hs) u

/-- 保存量の値 r に属するモードへの射影の対角成分。 -/
def ch5SectorIndicator {I : Type} (q : I → ℝ) (r : ℝ) (i : I) : ℝ := by
  classical
  exact if q i = r then 1 else 0

theorem ch5_sector_selection {I : Type} (q : I → ℝ) (r : ℝ)
    (A : Ch2Matrix I) (hs : Ch5Selection q A) :
    Ch5Selection (ch5SectorIndicator q r) A := by
  intro i j h
  apply hs i j
  intro he
  apply h
  simp only [ch5SectorIndicator, he]

/-- 期待値だけでなく、全保存量の各固有値セクターの確率も保存される。 -/
theorem ch5_sector_weight_preserved {I : Type} [Fintype I] (q : I → ℝ) (r : ℝ)
    (A : Ch2Matrix I) (hU : Ch5InnerPreserving (ch5Apply A)) (hs : Ch5Selection q A)
    (u : TemporalAmplitude I) :
    ch5Expectation (ch5SectorIndicator q r) (ch5Apply A u) =
      ch5Expectation (ch5SectorIndicator q r) u :=
  ch5_matrix_expectation_preserved _ A hU (ch5_sector_selection q r A hs) u

/-- ブロック内部だけの候補操作。z を変える相互作用はまだ扱わない。 -/
def ch5BlockApply {Z I : Type} [Fintype I] (A : Z → Ch2Matrix I)
    (u : Ch2BlockAmplitude Z I) : Ch2BlockAmplitude Z I := fun z => ch5Apply (A z) (u z)

theorem ch5_block_weight_preserved {Z I : Type} [Fintype Z] [Fintype I]
    (A : Z → Ch2Matrix I) (hA : ∀ z, Ch5InnerPreserving (ch5Apply (A z)))
    (u : Ch2BlockAmplitude Z I) : ch2TotalWeight (ch5BlockApply A u) = ch2TotalWeight u := by
  unfold ch2TotalWeight
  apply Finset.sum_congr rfl
  intro z _
  exact ch5_innerPreserving_weight (ch5Apply (A z)) (hA z) (u z)

theorem ch5_block_physical {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (L : Ch2Labels Z I) (A : Z → Ch2Matrix I)
    (hA : ∀ z, Ch5InnerPreserving (ch5Apply (A z)))
    (hC : ∀ z, Ch5Selection (ch5ShellValue b L z) (A z))
    (u : Ch2BlockAmplitude Z I) (hu : Ch2AmplitudePhysical (ch2Allowed b L) u) :
    Ch2AmplitudePhysical (ch2Allowed b L) (ch5BlockApply A u) := by
  have hk := (ch5_physical_kernel_iff b L u).mp hu
  apply (ch5_physical_kernel_iff b L _).mpr
  refine ⟨(ch5_block_weight_preserved A hA u).trans hk.1, ?_⟩
  intro z
  change ch5DiagonalAction (ch5ShellValue b L z) (ch5Apply (A z) (u z)) = 0
  rw [ch5_selection_commutes _ _ (hC z), hk.2 z]
  funext i
  simp [ch5Apply]

/-- 任意の指定された全共役量 q を保存する場合、空間ラベルごとの期待値も保存。 -/
theorem ch5_block_charge_preserved {Z I : Type} [Fintype Z] [Fintype I]
    (q : Z → I → ℝ) (A : Z → Ch2Matrix I)
    (hA : ∀ z, Ch5InnerPreserving (ch5Apply (A z))) (hq : ∀ z, Ch5Selection (q z) (A z))
    (u : Ch2BlockAmplitude Z I) :
    ch3DiagonalCharge q (ch5BlockApply A u) = ch3DiagonalCharge q u := by
  unfold ch3DiagonalCharge
  apply Finset.sum_congr rfl
  intro z _
  simpa only [ch5_expectation_formula, ch5BlockApply] using
    ch5_matrix_expectation_preserved (q z) (A z) (hA z) (hq z) (u z)

/-- 内部純粋ブロックから構成される密度行列への持ち上げ。 -/
def ch5PhysicalOutput {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (L : Ch2Labels Z I) (A : Z → Ch2Matrix I)
    (hA : ∀ z, Ch5InnerPreserving (ch5Apply (A z)))
    (hC : ∀ z, Ch5Selection (ch5ShellValue b L z) (A z))
    (u : Ch2BlockAmplitude Z I) (hu : Ch2AmplitudePhysical (ch2Allowed b L) u) :
    Ch2PhysicalState (ch2Allowed b L) :=
  ch2StateOfAmplitude _ _ (ch5_block_physical b L A hA hC u hu)

/-- 有限凸混合の二成分の場合。一般密度行列の分解独立性はまだ証明しない。 -/
def ch5MixedOutput {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (L : Ch2Labels Z I) (A : Z → Ch2Matrix I)
    (hA : ∀ z, Ch5InnerPreserving (ch5Apply (A z)))
    (hC : ∀ z, Ch5Selection (ch5ShellValue b L z) (A z))
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (u v : Ch2BlockAmplitude Z I)
    (hu : Ch2AmplitudePhysical (ch2Allowed b L) u)
    (hv : Ch2AmplitudePhysical (ch2Allowed b L) v) : Ch2PhysicalState (ch2Allowed b L) :=
  ch2MixPhysical _ r hr0 hr1 (ch5PhysicalOutput b L A hA hC u hu)
    (ch5PhysicalOutput b L A hA hC v hv)

/-! ## 5.4　非自明な二チャネル遷移の具体例
相互作用の候補として実係数の反射行列 [[3/5,4/5],[4/5,-3/5]] を用いる。
入力と出力に異なる個別共役量を割り当てても全共役量が等しければ矛盾しない。
この行列の数値は保存則から決定された値ではない。 -/

def ch5Reflect (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then ((3/5 : ℝ) : ℂ) * u 0 + ((4/5 : ℝ) : ℂ) * u 1
    else ((4/5 : ℝ) : ℂ) * u 0 - ((3/5 : ℝ) : ℂ) * u 1

theorem ch5_reflect_inner :
    Ch5InnerPreserving ch5Reflect := by
  intro u v
  have h3 : star ((3/5 : ℝ) : ℂ) =
      ((3/5 : ℝ) : ℂ) := by simp
  have h4 : star ((4/5 : ℝ) : ℂ) =
      ((4/5 : ℝ) : ℂ) := by simp
  have hzero (w : TemporalAmplitude (Fin 2)) :
      ch5Reflect w 0 =
      ((3/5 : ℝ) : ℂ) * w 0 +
      ((4/5 : ℝ) : ℂ) * w 1 := by
    norm_num [ch5Reflect]
  have hone (w : TemporalAmplitude (Fin 2)) :
      ch5Reflect w 1 =
      ((4/5 : ℝ) : ℂ) * w 0 -
      ((3/5 : ℝ) : ℂ) * w 1 := by
    norm_num [ch5Reflect]
  simp only [temporalInner, Fin.sum_univ_two,
    hzero, hone, star_add, star_sub, star_mul, h3, h4]
  push_cast <;> ring

theorem ch5_reflect_involution (u : TemporalAmplitude (Fin 2)) : ch5Reflect (ch5Reflect u) = u := by
  funext i
  fin_cases i <;> norm_num [ch5Reflect] <;> ring

def ch5ReflectLinear : TemporalAmplitude (Fin 2) →ₗ[ℂ] TemporalAmplitude (Fin 2) where
  toFun := ch5Reflect
  map_add' := by
    intro u v
    funext i
    by_cases h : i = 0 <;> simp [ch5Reflect, h, Pi.add_apply] <;> ring
  map_smul' := by
    intro a u
    funext i
    by_cases h : i = 0 <;> simp [ch5Reflect, h, Pi.smul_apply, smul_eq_mul] <;> ring

theorem ch5_reflect_bijective : Function.Bijective ch5Reflect := by
  constructor
  · intro u v h
    have he := congrArg ch5Reflect h
    simpa only [ch5_reflect_involution] using he
  · intro u
    exact ⟨ch5Reflect u, ch5_reflect_involution u⟩

/-- 具体例を一般の行列作用へ接続する。 -/
def ch5ReflectMatrix : Ch2Matrix (Fin 2) := fun i j =>
  if i = 0 then (if j = 0 then ((3/5 : ℝ) : ℂ) else ((4/5 : ℝ) : ℂ))
  else (if j = 0 then ((4/5 : ℝ) : ℂ) else -((3/5 : ℝ) : ℂ))

theorem ch5_reflect_matrix_apply (u : TemporalAmplitude (Fin 2)) :
    ch5Apply ch5ReflectMatrix u = ch5Reflect u := by
  funext i
  by_cases hi : i = 0 <;>
    norm_num [ch5Apply, ch5ReflectMatrix, ch5Reflect, Fin.sum_univ_two, hi] <;> ring

theorem ch5_reflect_matrix_inner : Ch5InnerPreserving (ch5Apply ch5ReflectMatrix) := by
  intro u v
  rw [ch5_reflect_matrix_apply, ch5_reflect_matrix_apply]
  exact ch5_reflect_inner u v

def ch5Input : TemporalAmplitude (Fin 2) := fun i => if i = 0 then 1 else 0

def ch5Output : TemporalAmplitude (Fin 2) := ch5Reflect ch5Input

theorem ch5_input_weight : totalWeight ch5Input = 1 := by
  norm_num [totalWeight, bornWeight, ch5Input, Fin.sum_univ_two]

theorem ch5_output_weight : totalWeight ch5Output = 1 :=
  (ch5_innerPreserving_weight ch5Reflect ch5_reflect_inner ch5Input).trans ch5_input_weight

theorem ch5_output_zero : ch5Output 0 = ((3/5 : ℝ) : ℂ) := by norm_num [ch5Output, ch5Reflect, ch5Input]

theorem ch5_output_one : ch5Output 1 = ((4/5 : ℝ) : ℂ) := by norm_num [ch5Output, ch5Reflect, ch5Input]

theorem ch5_output_probability_zero : bornWeight ch5Output 0 = 9/25 := by
  rw [bornWeight, ch5_output_zero]
  norm_num [Complex.norm_real]

theorem ch5_output_probability_one : bornWeight ch5Output 1 = 16/25 := by
  rw [bornWeight, ch5_output_one]
  norm_num [Complex.norm_real]

theorem ch5_transition_nontrivial : ch5Output ≠ ch5Input := by
  intro h
  have he := congrArg (fun u : TemporalAmplitude (Fin 2) => bornWeight u 1) h
  rw [ch5_output_probability_one] at he
  norm_num [bornWeight, ch5Input] at he

/-! ## 5.5　二体系の自由チャネルと全共役量
二つの区別可能な系のチャネル |0,1⟩ と |1,0⟩ を残す。
E,F が同じ運動量 p に対して許容なら、交換前後の各自由質量殻も保たれる。
E と F の成分は全保存量への寄与であり、時計の発展生成子との同定は未決。 -/

def ch5ChargeA (E F : EnergyVector) (i : Fin 2) : EnergyVector := if i = 0 then E else F

def ch5ChargeB (E F : EnergyVector) (i : Fin 2) : EnergyVector := if i = 0 then F else E

def ch5TotalCharge (E F : EnergyVector) (i : Fin 2) : EnergyVector :=
  ch5ChargeA E F i + ch5ChargeB E F i

theorem ch5_total_charge_constant (E F : EnergyVector) (i : Fin 2) :
    ch5TotalCharge E F i = E + F := by
  by_cases h : i = 0 <;> simp [ch5TotalCharge, ch5ChargeA, ch5ChargeB, h, add_comm]

theorem ch5_pair_matrix_selection
    (E F : EnergyVector) (a : TemporalIndex) :
    Ch5Selection
      (fun i => ch5TotalCharge E F i a)
      ch5ReflectMatrix := by
  intro i j h
  exfalso
  apply h
  change ch5TotalCharge E F i a =
    ch5TotalCharge E F j a
  rw [ch5_total_charge_constant E F i,
      ch5_total_charge_constant E F j]

def Ch5PairAllowed (b : ModelParameters) (p E F : Vec3) (i : Fin 2) : Prop :=
  onFreeMassShell b p (ch5ChargeA E F i) ∧ onFreeMassShell b p (ch5ChargeB E F i)

theorem ch5_pair_allowed (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (i : Fin 2) :
    Ch5PairAllowed b p E F i := by
  by_cases h : i = 0 <;> simp [Ch5PairAllowed, ch5ChargeA, ch5ChargeB, h, hE, hF]

theorem ch5_pair_input_output_physical (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b p E F i) (fun _ => ch5Input) ∧
    Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b p E F i) (fun _ => ch5Output) := by
  constructor
  · refine ⟨?_, ?_⟩
    · simpa [ch2TotalWeight, ch2BlockWeight] using ch5_input_weight
    · intro z i hi
      exact (hi (ch5_pair_allowed b p E F hE hF i)).elim
  · refine ⟨?_, ?_⟩
    · simpa [ch2TotalWeight, ch2BlockWeight] using ch5_output_weight
    · intro z i hi
      exact (hi (ch5_pair_allowed b p E F hE hF i)).elim

theorem ch5_constant_expectation {I : Type} [Fintype I] (q : ℝ)
    (u : TemporalAmplitude I) : ch5Expectation (fun _ => q) u = q * totalWeight u := by
  rw [ch5_expectation_formula]
  unfold totalWeight
  rw [Finset.mul_sum]

theorem ch5_pair_total_conserved (E F : EnergyVector) (a : TemporalIndex)
    (u : TemporalAmplitude (Fin 2)) :
    ch5Expectation (fun i => ch5TotalCharge E F i a) (ch5Reflect u) =
      ch5Expectation (fun i => ch5TotalCharge E F i a) u := by
  have he : (fun i => ch5TotalCharge E F i a) = (fun _ : Fin 2 => (E + F) a) := by
    funext i
    rw [ch5_total_charge_constant]
  simp only [he, ch5_constant_expectation,
    ch5_innerPreserving_weight ch5Reflect ch5_reflect_inner]

theorem ch5_chargeA_before (E F : EnergyVector) (a : TemporalIndex) :
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Input = E a := by
  rw [ch5_expectation_formula]
  norm_num [Fin.sum_univ_two, ch5ChargeA, ch5Input, bornWeight]

theorem ch5_chargeB_before (E F : EnergyVector) (a : TemporalIndex) :
    ch5Expectation (fun i => ch5ChargeB E F i a) ch5Input = F a := by
  rw [ch5_expectation_formula]
  norm_num [Fin.sum_univ_two, ch5ChargeB, ch5Input, bornWeight]

theorem ch5_chargeA_after (E F : EnergyVector) (a : TemporalIndex) :
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Output = (9/25)*E a + (16/25)*F a := by
  rw [ch5_expectation_formula, Fin.sum_univ_two, ch5_output_probability_zero, ch5_output_probability_one]
  norm_num [ch5ChargeA] <;> ring

theorem ch5_chargeB_after (E F : EnergyVector) (a : TemporalIndex) :
    ch5Expectation (fun i => ch5ChargeB E F i a) ch5Output = (9/25)*F a + (16/25)*E a := by
  rw [ch5_expectation_formula, Fin.sum_univ_two, ch5_output_probability_zero, ch5_output_probability_one]
  norm_num [ch5ChargeB] <;> ring

theorem ch5_pair_transfer (E F : EnergyVector) (a : TemporalIndex) :
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Output -
      ch5Expectation (fun i => ch5ChargeA E F i a) ch5Input = (16/25)*(F a - E a) ∧
    ch5Expectation (fun i => ch5ChargeB E F i a) ch5Output -
      ch5Expectation (fun i => ch5ChargeB E F i a) ch5Input = -(16/25)*(F a - E a) := by
  rw [ch5_chargeA_before, ch5_chargeB_before, ch5_chargeA_after, ch5_chargeB_after]
  constructor <;> ring

theorem ch5_pair_transfer_nonzero (E F : EnergyVector) (a : TemporalIndex) (h : E a ≠ F a) :
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Output ≠
      ch5Expectation (fun i => ch5ChargeA E F i a) ch5Input := by
  intro he
  have ht := (ch5_pair_transfer E F a).1
  rw [he, sub_self] at ht
  apply h
  linarith

/-- 同じ正の E₀ を持つ二モードの構成。第一成分を時計と同定するのではない。 -/
def ch5CommonBranchEnergy (e k : ℝ) : EnergyVector := vec3 e k 0

theorem ch5_common_branch_shell
    (b : ModelParameters) (p : Vec3) (e k : ℝ)
    (h : e^2 + k^2 =
      b.lightSpeed^2 * normSquared p +
      b.massParameter^2) :
    onFreeMassShell b p (ch5CommonBranchEnergy e k) ∧
    onFreeMassShell b p (ch5CommonBranchEnergy e (-k)) := by
  have hn (t : ℝ) :
      normSquared (ch5CommonBranchEnergy e t) =
      e^2 + t^2 := by
    norm_num [ch5CommonBranchEnergy, vec3,
      normSquared, dot3] <;> ring
  constructor
  · apply (freeMassShell_iff b p _).mpr
    calc
      normSquared (ch5CommonBranchEnergy e k) =
          e^2 + k^2 := hn k
      _ = b.lightSpeed^2 * normSquared p +
          b.massParameter^2 := h
  · apply (freeMassShell_iff b p _).mpr
    calc
      normSquared (ch5CommonBranchEnergy e (-k)) =
          e^2 + (-k)^2 := hn (-k)
      _ = e^2 + k^2 := by ring
      _ = b.lightSpeed^2 * normSquared p +
          b.massParameter^2 := h

theorem ch5_common_branch_distinct (e k : ℝ) (hk : k ≠ 0) :
    ch5CommonBranchEnergy e k ≠ ch5CommonBranchEnergy e (-k) := by
  intro h
  have he := congrFun h (1 : Fin 3)
  norm_num [ch5CommonBranchEnergy, vec3] at he
  apply hk
  linarith

theorem ch5_common_branch_positive (e k : ℝ) (he : 0 < e) :
    0 < ch5CommonBranchEnergy e k 0 ∧ 0 < ch5CommonBranchEnergy e (-k) 0 := by
  norm_num [ch5CommonBranchEnergy, vec3, he]

/-- 質量パラメータが正なら、p=0 で共通の正成分と異なる内部成分を持つ
    二つの自由モードが実際に構成できる。 -/
theorem ch5_common_positive_shell_exists (b : ModelParameters) (hm : 0 < b.massParameter) :
    ∃ E F : EnergyVector,
      onFreeMassShell b 0 E ∧ onFreeMassShell b 0 F ∧
      E 0 = F 0 ∧ 0 < E 0 ∧ E 1 ≠ F 1 := by
  let e : ℝ := (3/5)*b.massParameter
  let k : ℝ := (4/5)*b.massParameter
  have hs : e^2 + k^2 = b.lightSpeed^2 * normSquared (0 : Vec3) + b.massParameter^2 := by
    simp only [e, k, normSquared, dot3_zero_left, mul_zero, zero_add]
    ring
  have hp := ch5_common_branch_shell b 0 e k hs
  have he : 0 < e := by dsimp [e]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨ch5CommonBranchEnergy e k, ch5CommonBranchEnergy e (-k), hp.1, hp.2, ?_, ?_, ?_⟩
  · norm_num [ch5CommonBranchEnergy, vec3]
  · exact (ch5_common_branch_positive e k he).1
  · intro h
    norm_num [ch5CommonBranchEnergy, vec3] at h
    linarith

/-! ## 5.6　内部量子的相関の形成
複合振幅の二つの部分系は時間側に属する。古典空間ラベルではない。
非積性は有限純粋状態のもつれの代数的判定。Bell測定などは第十六章。 -/

def ch5Embed (u : TemporalAmplitude (Fin 2)) : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = 0 then (if j = 1 then u 0 else 0)
    else (if j = 0 then u 1 else 0)

def Ch5Product (w : Fin 2 → Fin 2 → ℂ) : Prop :=
  ∃ a b : TemporalAmplitude (Fin 2), ∀ i j, w i j = a i * b j

theorem ch5_embed_weight (u : TemporalAmplitude (Fin 2)) :
    (∑ i : Fin 2, ∑ j : Fin 2, ‖ch5Embed u i j‖^2) = totalWeight u := by
  norm_num [Fin.sum_univ_two, ch5Embed, totalWeight, bornWeight]

theorem ch5_input_product : Ch5Product (ch5Embed ch5Input) := by
  refine ⟨basisAmplitude (0 : Fin 2), basisAmplitude (1 : Fin 2), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [ch5Embed, ch5Input, basisAmplitude]

theorem ch5_product_determinant_zero (w : Fin 2 → Fin 2 → ℂ) (h : Ch5Product w) :
    w 0 0 * w 1 1 - w 0 1 * w 1 0 = 0 := by
  obtain ⟨a, b, hab⟩ := h
  simp only [hab]
  ring

theorem ch5_output_nonproduct : ¬ Ch5Product (ch5Embed ch5Output) := by
  intro h
  have he := ch5_product_determinant_zero _ h
  have h01 : ch5Embed ch5Output 0 1 = ((3/5 : ℝ) : ℂ) := by
    simpa [ch5Embed] using ch5_output_zero
  have h10 : ch5Embed ch5Output 1 0 = ((4/5 : ℝ) : ℂ) := by
    simpa [ch5Embed] using ch5_output_one
  have h00 : ch5Embed ch5Output 0 0 = 0 := by norm_num [ch5Embed]
  have h11 : ch5Embed ch5Output 1 1 = 0 := by norm_num [ch5Embed]
  rw [h00, h11, h01, h10] at he
  norm_num at he

/-- 全量を固定したチャネル内部で、積状態から非積状態への遷移がある。 -/
theorem ch5_pair_correlation_certificate (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    (∀ i, Ch5PairAllowed b p E F i) ∧
    (∀ i, ch5TotalCharge E F i = E + F) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, ‖ch5Embed ch5Output i j‖^2) = 1 ∧
    Ch5Product (ch5Embed ch5Input) ∧ ¬ Ch5Product (ch5Embed ch5Output) := by
  refine ⟨ch5_pair_allowed b p E F hE hF, ch5_total_charge_constant E F, ?_,
    ch5_input_product, ch5_output_nonproduct⟩
  exact (ch5_embed_weight ch5Output).trans ch5_output_weight

/-! ## 5.7　独立時間発展への有限代数上の制限
静的な線形生成子の合成についてだけ扱う。微分接続・指数発展は未証明。
量子曲率の全条件を交換子だけに置き換えてはならない。 -/

def Ch5OrderIndependent {I : Type} (U : Fin 3 → TemporalAmplitude I → TemporalAmplitude I) : Prop :=
  ∀ a b u, U a (U b u) = U b (U a u)

theorem ch5_diagonal_generators_commute {I : Type} (q r : I → ℝ) (u : TemporalAmplitude I) :
    ch5DiagonalAction q (ch5DiagonalAction r u) =
      ch5DiagonalAction r (ch5DiagonalAction q u) := by
  funext i
  unfold ch5DiagonalAction
  ring

theorem ch5_free_directions_order_independent {I : Type} (E : I → EnergyVector) :
    Ch5OrderIndependent (fun a => ch4EnergyAction E a) := by
  intro a b u
  exact ch5_diagonal_generators_commute (fun i => E i a) (fun i => E i b) u

/-- 静的な相互作用が内部対角生成子と順序独立なら、異なる固有値間を結ばない。 -/
theorem ch5_static_interaction_obstruction {I : Type} [Fintype I]
    (q : I → ℝ) (A : Ch2Matrix I) (i j : I) (hq : q i ≠ q j) (hA : A i j ≠ 0) :
    ¬ (∀ u, ch5DiagonalAction q (ch5Apply A u) = ch5Apply A (ch5DiagonalAction q u)) := by
  intro h
  exact hA (ch5_commutes_selection q A h i j hq)

/-! ## 5.8　統合と未決の仕様
既存の保存則・質量殻は相互作用の一意性を保証しない。
次の仕様は実装・局所性・物理的観測量との接続を別途要求するためのもの。 -/

def Ch5PhysicalImplementationGoal {S : Type} (allowedOperation : (S → S) → Prop)
    (conserved : S → EnergyVector) (physical : S → Prop) : Prop :=
  ∃ U : S → S, allowedOperation U ∧ Function.Bijective U ∧
    (∀ s, physical s → physical (U s)) ∧
    (∀ s, conserved (U s) = conserved s) ∧ ∃ s, physical s ∧ U s ≠ s

/-- 本章の有限チャネルの証明を同一の候補操作でまとめる。
    全保存量の等しさと個別移動・非積性を区別する。 -/
theorem ch05_dynamics_certificate (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch5InnerPreserving ch5Reflect ∧ Function.Bijective ch5Reflect ∧
    (∀ i, Ch5PairAllowed b p E F i) ∧
    (∀ a, ch5Expectation (fun i => ch5TotalCharge E F i a) ch5Output =
      ch5Expectation (fun i => ch5TotalCharge E F i a) ch5Input) ∧
    ch5Output ≠ ch5Input ∧ ¬ Ch5Product (ch5Embed ch5Output) := by
  exact ⟨ch5_reflect_inner, ch5_reflect_bijective,
    ch5_pair_allowed b p E F hE hF, fun a => ch5_pair_total_conserved E F a ch5Input,
    ch5_transition_nontrivial, ch5_output_nonproduct⟩

/-! ## 5.9　公理依存監査
監査出力はコンパイル後に確認する。物理的入力は定義・型・引数にも現れる。
-/

#print axioms ch5_diagonal_kernel_iff
#print axioms ch5_physical_kernel_iff
#print axioms ch5_normalized_kernel_exists_iff
#print axioms ch5_selection_iff_commutes
#print axioms ch5_vector_selection
#print axioms ch5_innerPreserving_injective
#print axioms ch5_expectation_formula
#print axioms ch5_matrix_expectation_preserved
#print axioms ch5_sector_weight_preserved
#print axioms ch5_block_physical
#print axioms ch5_block_charge_preserved
#print axioms ch5PhysicalOutput
#print axioms ch5MixedOutput
#print axioms ch5_reflect_inner
#print axioms ch5_reflect_bijective
#print axioms ch5_reflect_matrix_inner
#print axioms ch5_output_weight
#print axioms ch5_transition_nontrivial
#print axioms ch5_pair_input_output_physical
#print axioms ch5_pair_total_conserved
#print axioms ch5_pair_matrix_selection
#print axioms ch5_pair_transfer
#print axioms ch5_pair_transfer_nonzero
#print axioms ch5_common_branch_shell
#print axioms ch5_common_branch_positive
#print axioms ch5_common_positive_shell_exists
#print axioms ch5_output_nonproduct
#print axioms ch5_pair_correlation_certificate
#print axioms ch5_free_directions_order_independent
#print axioms ch5_static_interaction_obstruction
#print axioms ch3_conservation_not_unique
#print axioms ch05_dynamics_certificate

end TemporalReconstruction
