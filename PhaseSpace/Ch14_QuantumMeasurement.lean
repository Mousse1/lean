module

public import PhaseSpace.Ch13_BoundStatesScattering

/-!
# 第五部　測定・相関・多体系
# 第十四章　量子測定と条件付き状態更新
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
L1. 第一〜十三章の有限時間側の複素振幅・Born 重み・行列を継承する。
L2. 有限 Kraus 族を測定候補として選ぶ。完全性は独立の検査条件であり、
    保存則だけから任意の測定が実現できるとは仮定しない。
L3. 非規格化更新・選択的規格化・結果を捨てた更新を区別する。
    確率零の結果には条件付き状態を要求しない。
L4. 装置との相関形成と全保存量の保存を検査する。対象単独の選択則を
    装置込みの選択則と混同しない。古典時間の固定方向は仮定しない。

Kraus 表現の有限正性と補助系上の正性、二モードの具体的射影測定、
保存的な記録装置と閉じた系での測定の障害を扱う。
一般の WAY 定理、任意の物理測定の存在、連続位置測定、単一結果の
実在的発生機構、不可逆性はこの章からは結論しない。
実行：lake build +PhaseSpace.Ch14_QuantumMeasurement
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 14.1　有限測定の振幅表示と条件付き更新 -/

def ch14Branch {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) : TemporalAmplitude I := ch5Apply (K r) u

def ch14Probability {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) : ℝ := totalWeight (ch14Branch K r u)

def Ch14PureComplete {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) : Prop :=
  ∀ u : TemporalAmplitude I, (∑ r, ch14Probability K r u) = totalWeight u

theorem ch14_probability_nonneg {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) : 0 ≤ ch14Probability K r u :=
  totalWeight_nonneg _

theorem ch14_probability_sum {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (hK : Ch14PureComplete K)
    (u : TemporalAmplitude I) (hu : IsNormalized u) :
    (∑ r, ch14Probability K r u) = 1 := (hK u).trans hu

theorem ch14_probability_bounds {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (hK : Ch14PureComplete K)
    (u : TemporalAmplitude I) (hu : IsNormalized u) (r : R) :
    0 ≤ ch14Probability K r u ∧ ch14Probability K r u ≤ 1 := by
  classical
  refine ⟨ch14_probability_nonneg K r u, ?_⟩
  rw [← ch14_probability_sum K hK u hu]
  exact Finset.single_le_sum (fun j _ => ch14_probability_nonneg K j u) (Finset.mem_univ r)

def ch14Normalize {I : Type} [Fintype I] (u : TemporalAmplitude I) : TemporalAmplitude I :=
  ch9Scale (Real.sqrt (totalWeight u))⁻¹ u

theorem ch14_normalize_weight {I : Type} [Fintype I]
    (u : TemporalAmplitude I) (h : 0 < totalWeight u) : IsNormalized (ch14Normalize u) := by
  change totalWeight (ch9Scale (Real.sqrt (totalWeight u))⁻¹ u) = 1
  rw [ch9_scale_weight, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ (ne_of_gt h)]

def ch14Conditional {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  ch14Normalize (ch14Branch K r u)

theorem ch14_conditional_normalized {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) (h : 0 < ch14Probability K r u) :
    IsNormalized (ch14Conditional K r u) := ch14_normalize_weight _ h

theorem ch14_zero_branch {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) :
    ch14Probability K r u = 0 ↔ ch14Branch K r u = 0 := totalWeight_eq_zero_iff _

/-- 分岐の Born 重みを確率で割る。零確率の場合には適用しない。 -/
theorem ch14_conditional_born {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) (h : 0 < ch14Probability K r u) (i : I) :
    bornWeight (ch14Conditional K r u) i =
      bornWeight (ch14Branch K r u) i / ch14Probability K r u := by
  change bornWeight (ch9Scale (Real.sqrt (ch14Probability K r u))⁻¹ (ch14Branch K r u)) i = _
  rw [ch9_scale_born, inv_pow, Real.sq_sqrt h.le]
  ring

/-! ## 14.2　行列の Kraus 更新と正性
有限行列上の随伴と K A K†。正性は第2章の二次形式で定義する。 -/

def ch14Adjoint {I : Type} (K : Ch2Matrix I) : Ch2Matrix I := fun i j => star (K j i)

def ch14Sandwich {I : Type} [Fintype I] (K A : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => ∑ k, ∑ l, K i k * A k l * star (K j l)

def Ch14Positive {I : Type} [Fintype I] (A : Ch2Matrix I) : Prop :=
  ∀ v : TemporalAmplitude I, 0 ≤ (ch2Quadratic A v).re

def Ch14Hermitian {I : Type} (A : Ch2Matrix I) : Prop := ∀ i j, star (A j i) = A i j

theorem ch14_sandwich_outer {I : Type} [Fintype I] (K : Ch2Matrix I)
    (u : TemporalAmplitude I) :
    ch14Sandwich K (ch2Outer u) = ch2Outer (ch5Apply K u) := by
  funext i j
  unfold ch14Sandwich ch2Outer ch5Apply
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [star_mul]
  ring

theorem ch14_sandwich_hermitian
    {I : Type} [Fintype I]
    (K A : Ch2Matrix I)
    (hA : Ch14Hermitian A) :
    Ch14Hermitian (ch14Sandwich K A) := by
  intro i j
  unfold ch14Sandwich
  simp only [star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hA k l]
  ring

/-- ⟨v, K A K† v⟩ = ⟨K† v, A K† v⟩。有限和の順序交換だけを使用。 -/
theorem ch14_sandwich_quadratic {I : Type} [Fintype I] (K A : Ch2Matrix I)
    (v : TemporalAmplitude I) :
    ch2Quadratic (ch14Sandwich K A) v = ch2Quadratic A (ch5Apply (ch14Adjoint K) v) := by
  calc
    ch2Quadratic (ch14Sandwich K A) v =
        ∑ i, ∑ j, ∑ k, ∑ l, star (v i) * (K i k * A k l * star (K j l)) * v j := by
          unfold ch2Quadratic ch14Sandwich
          simp only [Finset.mul_sum, Finset.sum_mul]
    _ =
        ∑ i, ∑ k, ∑ l, ∑ j, star (v i) * (K i k * A k l * star (K j l)) * v j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, ∑ i, ∑ j, star (v i) * (K i k * A k l * star (K j l)) * v j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
    _ = ch2Quadratic A (ch5Apply (ch14Adjoint K) v) := by
          unfold ch2Quadratic ch5Apply ch14Adjoint
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          simp only [star_sum, star_mul, star_star]
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

theorem ch14_sandwich_positive {I : Type} [Fintype I] (K A : Ch2Matrix I)
    (hA : Ch14Positive A) : Ch14Positive (ch14Sandwich K A) := by
  intro v
  rw [ch14_sandwich_quadratic]
  exact hA _

/-- 補助系 J に恒等作用をする K ⊗ I。補助系の状態は積状態に限定しない。 -/
def ch14Lift {I J : Type} (K : Ch2Matrix I) : Ch2Matrix (I × J) := by
  classical
  exact fun i j => if i.2 = j.2 then K i.1 j.1 else 0

theorem ch14_extended_positive {I J : Type} [Fintype I] [Fintype J]
    (K : Ch2Matrix I) (A : Ch2Matrix (I × J)) (hA : Ch14Positive A) :
    Ch14Positive (ch14Sandwich (ch14Lift K) A) := ch14_sandwich_positive _ A hA

/-! ## 14.2a　効果演算子 E=K†K -/

def ch14Identity {I : Type} : Ch2Matrix I := by
  classical
  exact fun i j => if i = j then 1 else 0

theorem ch14_identity_quadratic {I : Type} [Fintype I] (v : TemporalAmplitude I) :
    ch2Quadratic ch14Identity v = temporalInner v v := by
  classical
  unfold ch2Quadratic temporalInner
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : I, (if i = j then star (v i)*v i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [ch14Identity]
      · simp [ch14Identity, h]
    _ = _ := by simp

def ch14Effect {I : Type} [Fintype I] (K : Ch2Matrix I) : Ch2Matrix I :=
  ch14Sandwich (ch14Adjoint K) ch14Identity

theorem ch14_effect_probability {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) :
    ch8EffectWeight (ch14Effect (K r)) u = ch14Probability K r u := by
  unfold ch8EffectWeight ch14Effect ch14Probability ch14Branch
  rw [ch14_sandwich_quadratic]
  have h : ch14Adjoint (ch14Adjoint (K r)) = K r := by
    funext i j
    simp [ch14Adjoint]
  rw [h, ch14_identity_quadratic, temporalInner_self, Complex.ofReal_re]

theorem ch14_effect_positive {I : Type} [Fintype I] (K : Ch2Matrix I) :
    Ch14Positive (ch14Effect K) := by
  intro v
  change ch8EffectWeight (ch14Effect K) v ≥ 0
  have h := ch14_effect_probability (fun _ : Unit => K) () v
  rw [h]
  exact ch14_probability_nonneg _ _ _

/-! ## 14.3　混合状態の結果確率と非選択更新
行ごとの検出ベクトルによる完全性を第8章の trace resolution と同じ形で課す。
これは独立した測定構成条件であり、任意の行列族について成立するわけではない。 -/

def ch14Row {I : Type} (K : Ch2Matrix I) (i : I) : TemporalAmplitude I :=
  fun j => star (K i j)

theorem ch14_sandwich_trace {I : Type} [Fintype I] (K A : Ch2Matrix I) :
    ch2Trace (ch14Sandwich K A) = ∑ i, ch8EffectWeight A (ch14Row K i) := by
  unfold ch2Trace ch8EffectWeight
  apply Finset.sum_congr rfl
  intro i _
  unfold ch14Sandwich ch2Quadratic ch14Row
  simp only [star_star]

def Ch14Complete {I R : Type} [Fintype I] [Fintype R] (K : R → Ch2Matrix I) : Prop :=
  ∀ A : Ch2Matrix I, (∑ r, ∑ i, ch8EffectWeight A (ch14Row (K r) i)) = ch2Trace A

def ch14MixedProbability {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (A : Ch2Matrix I) : ℝ := ch2Trace (ch14Sandwich (K r) A)

theorem ch14_mixed_pure_probability {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) :
    ch14MixedProbability K r (ch2Outer u) = ch14Probability K r u := by
  unfold ch14MixedProbability ch14Probability ch14Branch
  rw [ch14_sandwich_outer, ch2_outer_trace]

theorem ch14_mixed_probability_nonneg {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (A : Ch2Matrix I) (hA : Ch14Positive A) : 0 ≤ ch14MixedProbability K r A := by
  unfold ch14MixedProbability
  rw [ch14_sandwich_trace]
  exact Finset.sum_nonneg (fun i _ => hA _)

theorem ch14_mixed_probability_sum {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (hK : Ch14Complete K) (A : Ch2Matrix I) :
    (∑ r, ch14MixedProbability K r A) = ch2Trace A := by
  unfold ch14MixedProbability
  simp_rw [ch14_sandwich_trace]
  exact hK A

theorem ch14_complete_pure {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (hK : Ch14Complete K) : Ch14PureComplete K := by
  intro u
  have h := ch14_mixed_probability_sum K hK (ch2Outer u)
  simpa only [ch14_mixed_pure_probability, ch2_outer_trace] using h

def ch14Nonselective {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (A : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => ∑ r, ch14Sandwich (K r) A i j

theorem ch14_nonselective_trace {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (A : Ch2Matrix I) :
    ch2Trace (ch14Nonselective K A) = ∑ r, ch14MixedProbability K r A := by
  unfold ch2Trace ch14Nonselective ch14MixedProbability
  simp only [Complex.re_sum]
  exact Finset.sum_comm

theorem ch14_nonselective_normalized {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (hK : Ch14Complete K) (A : Ch2Matrix I)
    (hA : ch2Trace A = 1) : ch2Trace (ch14Nonselective K A) = 1 := by
  rw [ch14_nonselective_trace, ch14_mixed_probability_sum K hK, hA]

theorem ch14_nonselective_hermitian {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (A : Ch2Matrix I) (hA : Ch14Hermitian A) :
    Ch14Hermitian (ch14Nonselective K A) := by
  intro i j
  unfold ch14Nonselective
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact ch14_sandwich_hermitian (K r) A hA i j

theorem ch14_nonselective_quadratic {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (A : Ch2Matrix I) (v : TemporalAmplitude I) :
    ch2Quadratic (ch14Nonselective K A) v = ∑ r, ch2Quadratic (ch14Sandwich (K r) A) v := by
  unfold ch2Quadratic ch14Nonselective
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ r, star (v i) * ch14Sandwich (K r) A i j * v j) =
        ∑ i, ∑ r, ∑ j, star (v i) * ch14Sandwich (K r) A i j * v j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

theorem ch14_nonselective_positive {I R : Type} [Fintype I] [Fintype R]
    (K : R → Ch2Matrix I) (A : Ch2Matrix I) (hA : Ch14Positive A) :
    Ch14Positive (ch14Nonselective K A) := by
  intro v
  rw [ch14_nonselective_quadratic, Complex.re_sum]
  exact Finset.sum_nonneg (fun r _ => ch14_sandwich_positive (K r) A hA v)

theorem ch14_nonselective_extended_positive {I J R : Type}
    [Fintype I] [Fintype J] [Fintype R] (K : R → Ch2Matrix I)
    (A : Ch2Matrix (I × J)) (hA : Ch14Positive A) :
    Ch14Positive (ch14Nonselective (fun r => ch14Lift (K r)) A) :=
  ch14_nonselective_positive _ A hA

/-- 実数倍を用いた混合分岐の規格化。 -/
def ch14ScaleMatrix {I : Type} (s : ℝ) (A : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => (s : ℂ) * A i j

theorem ch14_scale_trace {I : Type} [Fintype I] (s : ℝ) (A : Ch2Matrix I) :
    ch2Trace (ch14ScaleMatrix s A) = s * ch2Trace A := by
  unfold ch2Trace ch14ScaleMatrix
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.mul_sum]

theorem ch14_scale_positive {I : Type} [Fintype I] (s : ℝ) (hs : 0 ≤ s)
    (A : Ch2Matrix I) (hA : Ch14Positive A) : Ch14Positive (ch14ScaleMatrix s A) := by
  intro v
  have h : ch2Quadratic (ch14ScaleMatrix s A) v = (s : ℂ)*ch2Quadratic A v := by
    unfold ch2Quadratic ch14ScaleMatrix
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hs (hA v)

theorem ch14_scale_hermitian
    {I : Type} (s : ℝ) (A : Ch2Matrix I)
    (hA : Ch14Hermitian A) :
    Ch14Hermitian (ch14ScaleMatrix s A) := by
  intro i j
  unfold ch14ScaleMatrix
  rw [star_mul, hA i j]
  have hs : star (s : ℂ) = (s : ℂ) := by
    simp
  rw [hs]
  ring

def ch14MixedConditional {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (A : Ch2Matrix I) : Ch2Matrix I :=
  ch14ScaleMatrix (ch14MixedProbability K r A)⁻¹ (ch14Sandwich (K r) A)

theorem ch14_mixed_conditional_state {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (A : Ch2Matrix I) (hA : Ch14Positive A) (hH : Ch14Hermitian A)
    (hp : 0 < ch14MixedProbability K r A) :
    ch2Trace (ch14MixedConditional K r A) = 1 ∧
    Ch14Positive (ch14MixedConditional K r A) ∧ Ch14Hermitian (ch14MixedConditional K r A) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ch14MixedConditional
    rw [ch14_scale_trace]
    change (ch14MixedProbability K r A)⁻¹ * ch14MixedProbability K r A = 1
    exact inv_mul_cancel₀ (ne_of_gt hp)
  · exact ch14_scale_positive _ (inv_nonneg.mpr hp.le) _ (ch14_sandwich_positive _ A hA)
  · exact ch14_scale_hermitian _ _ (ch14_sandwich_hermitian _ A hH)

/-! ## 14.4　二モード射影測定と反復可能性 -/

def ch14ModeK (r : Fin 2) : Ch2Matrix (Fin 2) := fun i j =>
  if i = r ∧ j = r then 1 else 0

def ch14FringeK (r : Fin 2) : Ch2Matrix (Fin 2) := fun i j =>
  if r = 0 ∨ i = j then ((1/2 : ℝ) : ℂ) else -((1/2 : ℝ) : ℂ)

theorem ch14_mode_apply (r : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch14Branch ch14ModeK r u = ch9ModeProject r u := by
  funext i
  fin_cases r <;> fin_cases i <;>
    norm_num [ch14Branch, ch14ModeK, ch5Apply, ch9ModeProject, Fin.sum_univ_two]

theorem ch14_fringe_apply (r : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch14Branch ch14FringeK r u = ch9FringeProject r u := by
  funext i
  fin_cases r <;> fin_cases i <;>
    norm_num [ch14Branch, ch14FringeK, ch5Apply, ch9FringeProject, Fin.sum_univ_two] <;> ring

theorem ch14_mode_probability (r : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch14Probability ch14ModeK r u = bornWeight u r := by
  unfold ch14Probability
  rw [ch14_mode_apply, ch9_mode_project_probability]

theorem ch14_fringe_probability (r : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch14Probability ch14FringeK r u = ch8PortWeight (ch2Outer u) r := by
  unfold ch14Probability
  rw [ch14_fringe_apply, ch9_fringe_project_probability]

theorem ch14_mode_complete :
    Ch14PureComplete ch14ModeK := by
  intro u
  simp_rw [ch14_mode_probability]
  rfl

theorem ch14_fringe_complete : Ch14PureComplete ch14FringeK := by
  intro u
  simp_rw [ch14_fringe_probability]
  rw [ch8_port_sum, ch2_outer_trace]

theorem ch14_mode_repeat (r : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch14Branch ch14ModeK r (ch14Branch ch14ModeK r u) = ch14Branch ch14ModeK r u := by
  simp only [ch14_mode_apply, ch9_mode_project_idempotent]

theorem ch14_fringe_repeat (r : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch14Branch ch14FringeK r (ch14Branch ch14FringeK r u) = ch14Branch ch14FringeK r u := by
  simp only [ch14_fringe_apply, ch9_fringe_project_idempotent]

/-- 一般の冪等分岐では、規格化した直後の再測定確率は1。 -/
theorem ch14_repeat_probability_one {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (u : TemporalAmplitude I) (hp : 0 < ch14Probability K r u)
    (hr : ch14Branch K r (ch14Branch K r u) = ch14Branch K r u) :
    ch14Probability K r (ch14Conditional K r u) = 1 := by
  have hscale (s : ℝ) (v : TemporalAmplitude I) :
      ch14Branch K r (ch9Scale s v) = ch9Scale s (ch14Branch K r v) := by
    funext i
    unfold ch14Branch ch9Scale ch5Apply
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he : ch14Branch K r (ch14Conditional K r u) = ch14Conditional K r u := by
    unfold ch14Conditional ch14Normalize
    rw [hscale, hr]
  unfold ch14Probability
  rw [he]
  exact ch14_conditional_normalized K r u hp

theorem ch14_fringe_repeat_certain (r : Fin 2) (u : TemporalAmplitude (Fin 2))
    (hp : 0 < ch14Probability ch14FringeK r u) :
    ch14Probability ch14FringeK r (ch14Conditional ch14FringeK r u) = 1 :=
  ch14_repeat_probability_one _ r u hp (ch14_fringe_repeat r u)

/-- モード測定の非選択更新は非対角成分を消すが対角成分は保つ。 -/
theorem ch14_mode_dephase (A : Ch2Matrix (Fin 2)) (i j : Fin 2) :
    ch14Nonselective ch14ModeK A i j = if i = j then A i i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [ch14Nonselective, ch14Sandwich, ch14ModeK, Fin.sum_univ_two]

theorem ch14_mode_mixed_complete :
    Ch14Complete ch14ModeK := by
  intro A
  have h :
      ch2Trace (ch14Nonselective ch14ModeK A) =
        ch2Trace A := by
    unfold ch2Trace
    simp [ch14_mode_dephase]

  rw [ch14_nonselective_trace] at h
  unfold ch14MixedProbability at h
  simpa only [ch14_sandwich_trace] using h
/-- 干渉射影の各行の効果は、対応する結果確率の半分になる。 -/
theorem ch14_fringe_row_effect (A : Ch2Matrix (Fin 2)) (r i : Fin 2) :
    ch8EffectWeight A (ch14Row (ch14FringeK r) i) = ch8PortWeight A r / 2 := by
  let s : ℝ := if r = 1 ∧ i = 1 then -1/2 else 1/2
  have hs : s^2 = 1/4 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hrow : ch14Row (ch14FringeK r) i = ch9Scale s (ch6BinaryKet 1 r) := by
    funext j
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      norm_num [s, ch14Row, ch14FringeK, ch9Scale, ch6BinaryKet] <;> ring
  rw [hrow, ch9_scale_effect, hs, ch8PortWeight]
  ring

theorem ch14_fringe_mixed_complete : Ch14Complete ch14FringeK := by
  intro A
  change (∑ r : Fin 2, ∑ i : Fin 2, ch8EffectWeight A (ch14Row (ch14FringeK r) i)) = ch2Trace A
  simp_rw [ch14_fringe_row_effect]
  calc
    _ = ∑ r, ch8PortWeight A r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Fin.sum_univ_two]
      ring
    _ = _ := ch8_port_sum A

/-! ## 14.5　保存則と装置を含む測定
対象単独で閉じた選択則を課した場合の障害。装置込みの一般 WAY 定理ではない。 -/

theorem ch14_branch_constraint {I R : Type} [Fintype I] (K : R → Ch2Matrix I)
    (r : R) (C : I → ℝ) (hK : Ch5Selection C (K r)) (u : TemporalAmplitude I)
    (hu : ch5DiagonalAction C u = 0) :
    ch5DiagonalAction C (ch14Branch K r u) = 0 := by
  unfold ch14Branch
  rw [ch5_selection_commutes C (K r) hK u, hu]
  funext i
  change (∑ j, K r i j * (0 : ℂ)) = 0
  simp

theorem ch14_fringe_selection_obstruction (q : Fin 2 → ℝ) (hq : q 0 ≠ q 1) :
    ¬ Ch5Selection q (ch14FringeK 0) := by
  intro h
  have hz := h 0 1 hq
  norm_num [ch14FringeK] at hz

/-- 対象単独の保存選択則を満たす二モード分岐では位相反転を識別できない。 -/
theorem ch14_closed_branch_blind (q : Fin 2 → ℝ) (hq : q 0 ≠ q 1)
    (K : Ch2Matrix (Fin 2)) (hK : Ch5Selection q K) (u : TemporalAmplitude (Fin 2)) :
    totalWeight (ch5Apply K (ch9Z u)) = totalWeight (ch5Apply K u) := by
  have h01 := hK 0 1 hq
  have h10 := hK 1 0 (Ne.symm hq)
  have hz (i : Fin 2) : ch5Apply K (ch9Z u) i = ch9Z (ch5Apply K u) i := by
    fin_cases i <;> norm_num [ch5Apply, Fin.sum_univ_two, ch9Z, h01, h10] <;> ring
  have he : ch5Apply K (ch9Z u) = ch9Z (ch5Apply K u) := funext hz
  rw [he, ch9_z_weight]

/-- 選択則を満たす単一分岐では、第8章の干渉確率を全入力について再現できない。
    分岐の事後状態を Lüders 型に限定しない確率レベルの障害。 -/
theorem ch14_closed_fringe_impossible
    (q : Fin 2 → ℝ) (hq : q 0 ≠ q 1)
    (K : Ch2Matrix (Fin 2))
    (hK : Ch5Selection q K) :
    ¬ (∀ u : TemporalAmplitude (Fin 2),
      totalWeight (ch5Apply K u) =
        ch8PortWeight (ch2Outer u) 0) := by
  intro hp
  let u := ch2PairAmplitude ()
  have he := ch14_closed_branch_blind q hq K hK u
  rw [hp (ch9Z u), hp u, (ch9_z_port_swap u).1] at he
  change ch8PortWeight ch8Before 1 =
    ch8PortWeight ch8Before 0 at he
  rw [ch8_before_ports.1, ch8_before_ports.2] at he
  norm_num at he

/-- 装置の二つの記録状態が同じ保存量を持つ場合、制御コピーで鋭いモード記録を作る。
    対象と装置を区別した Fin 2 × Fin 2 の振幅。 -/
def ch14Flip (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def ch14CopyIndex (z : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (z.1, if z.1 = 0 then z.2 else ch14Flip z.2)

theorem ch14_copy_index_involution (z : Fin 2 × Fin 2) :
    ch14CopyIndex (ch14CopyIndex z) = z := by
  rcases z with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [ch14CopyIndex, ch14Flip]

def ch14CopyPerm : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun := ch14CopyIndex
  invFun := ch14CopyIndex
  left_inv := ch14_copy_index_involution
  right_inv := ch14_copy_index_involution

def ch14Copy (u : TemporalAmplitude (Fin 2 × Fin 2)) : TemporalAmplitude (Fin 2 × Fin 2) :=
  ch9Pull ch14CopyIndex u

theorem ch14_copy_inner : Ch5InnerPreserving ch14Copy := by
  intro u v
  unfold temporalInner ch14Copy ch9Pull
  exact ch14CopyPerm.bijective.sum_comp (fun z => star (u z)*v z)

theorem ch14_copy_involution (u : TemporalAmplitude (Fin 2 × Fin 2)) : ch14Copy (ch14Copy u) = u := by
  funext z
  change u (ch14CopyIndex (ch14CopyIndex z)) = u z
  rw [ch14_copy_index_involution]

def ch14Blank (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2 × Fin 2) :=
  fun z => if z.2 = 0 then u z.1 else 0

def ch14Record (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2 × Fin 2) :=
  fun z => if z.1 = z.2 then u z.1 else 0

theorem ch14_copy_records (u : TemporalAmplitude (Fin 2)) :
    ch14Copy (ch14Blank u) = ch14Record u := by
  funext z
  rcases z with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [ch14Copy, ch9Pull, ch14CopyIndex, ch14Flip, ch14Blank, ch14Record]

theorem ch14_copy_charge (q : Fin 2 → ℝ) (d : ℝ)
    (u : TemporalAmplitude (Fin 2 × Fin 2)) :
    ch5Expectation (fun z => q z.1+d) (ch14Copy u) = ch5Expectation (fun z => q z.1+d) u := by
  apply ch5_expectation_preserved _ ch14Copy ch14_copy_inner
  intro v
  funext z
  rfl

theorem ch14_copy_vector_charge (q : Fin 2 → Vec3) (d : Vec3)
    (u : TemporalAmplitude (Fin 2 × Fin 2)) (a : Fin 3) :
    ch5Expectation (fun z => q z.1 a+d a) (ch14Copy u) =
      ch5Expectation (fun z => q z.1 a+d a) u := ch14_copy_charge (fun i => q i a) (d a) u

/-- 装置の結果 r で条件付ける前の対象振幅。 -/
def ch14RecordBranch (v : TemporalAmplitude (Fin 2 × Fin 2)) (r : Fin 2) :
    TemporalAmplitude (Fin 2) := fun i => v (i,r)

theorem ch14_copy_branch (u : TemporalAmplitude (Fin 2)) (r : Fin 2) :
    ch14RecordBranch (ch14Copy (ch14Blank u)) r = ch14Branch ch14ModeK r u := by
  rw [ch14_copy_records, ch14_mode_apply] <;> rfl

theorem ch14_copy_probability (u : TemporalAmplitude (Fin 2)) (r : Fin 2) :
    totalWeight (ch14RecordBranch (ch14Copy (ch14Blank u)) r) = bornWeight u r := by
  rw [ch14_copy_branch]
  exact ch14_mode_probability r u

/-- 装置のラベルを捨てたときの対象密度行列。第十五章の縮約表示に接続する。 -/
def ch14Reduced (v : TemporalAmplitude (Fin 2 × Fin 2)) : Ch2Matrix (Fin 2) :=
  fun i j => ∑ r : Fin 2, ch2Outer (ch14RecordBranch v r) i j

theorem ch14_copy_reduced (u : TemporalAmplitude (Fin 2)) :
    ch14Reduced (ch14Copy (ch14Blank u)) = ch14Nonselective ch14ModeK (ch2Outer u) := by
  funext i j
  unfold ch14Reduced ch14Nonselective
  apply Finset.sum_congr rfl
  intro r _
  rw [ch14_copy_branch, ch14_sandwich_outer] <;> rfl

theorem ch14_record_dephase (u : TemporalAmplitude (Fin 2)) (i j : Fin 2) :
    ch14Reduced (ch14Copy (ch14Blank u)) i j = if i = j then ch2Outer u i i else 0 := by
  rw [ch14_copy_reduced, ch14_mode_dephase]

theorem ch14_copy_record_weight (u : TemporalAmplitude (Fin 2)) :
    totalWeight (ch14Copy (ch14Blank u)) = totalWeight u := by
  unfold totalWeight
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ r : Fin 2, totalWeight (ch14RecordBranch (ch14Copy (ch14Blank u)) r)) = _
  simp_rw [ch14_copy_probability]

theorem ch14_copy_record_normalized (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    IsNormalized (ch14Copy (ch14Blank u)) := (ch14_copy_record_weight u).trans hu

/-- 共役量が保存されるだけでなく、その全ベクトルセクターの重みも保つ。 -/
theorem ch14_copy_vector_sector (q : Fin 2 → Vec3) (d Q : Vec3)
    (u : TemporalAmplitude (Fin 2 × Fin 2)) :
    ch5Expectation (ch13VectorSector (fun z : Fin 2 × Fin 2 => q z.1+d) Q) (ch14Copy u) =
      ch5Expectation (ch13VectorSector (fun z : Fin 2 × Fin 2 => q z.1+d) Q) u := by
  apply ch5_expectation_preserved _ ch14Copy ch14_copy_inner
  intro v
  funext z
  rfl

/-- 装置込みの別の交換チャネル：対象の局所共役量は変化し得る。
    ただしこれは干渉射影を正確に実装したとの主張ではない。 -/
theorem ch14_exchange_record_example (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (a : Fin 3) (hne : E a ≠ F a) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b p E F) ∧
    Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b p E F i) (fun _ => ch5Output) ∧
    bornWeight ch5Output 1 = 16/25 ∧
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Output ≠
      ch5Expectation (fun i => ch5ChargeA E F i a) ch5Input :=
  ⟨ch13_pair_shell_scattering b p E F, (ch5_pair_input_output_physical b p E F hE hF).2,
    ch5_output_probability_one, ch5_pair_transfer_nonzero E F a hne⟩

/-! ## 14.6　物理的な測定との同定仕様
以下は公理でなく未決の検査仕様。位置・運動量の較正は第8〜10章と接続する。
測定後の状態と確率を同時に検査し、結果を選択した場合の局所保存を要求しない。
時計の読みは一般の状態関数とし、測定で保存するかは別途調べる。 -/

def Ch14PhysicalInstrumentGoal {S I R : Type} [Fintype I] [Fintype R]
    (physical : S → Prop) (repr : S → Ch2Matrix I) (K : R → Ch2Matrix I)
    (actualProb : S → R → ℝ) (actualAfter : S → R → S) : Prop :=
  Ch14Complete K ∧ (∃ s, physical s) ∧
  (∀ s, physical s → Ch14Positive (repr s) ∧ Ch14Hermitian (repr s) ∧ ch2Trace (repr s) = 1) ∧
  (∀ A, Ch14Positive A → Ch14Hermitian A → ch2Trace A = 1 →
    ∃ s, physical s ∧ repr s = A) ∧
  ∀ s r, physical s → actualProb s r = ch14MixedProbability K r (repr s) ∧
    (0 < actualProb s r → physical (actualAfter s r) ∧
      repr (actualAfter s r) = ch14MixedConditional K r (repr s))

/-- 時計を固定した測定と同定する場合の追加条件。一般の測定では必須でない。 -/
def Ch14FixedClockInstrument {S R : Type} (physical : S → Prop)
    (clock : S → ℝ) (prob : S → R → ℝ) (after : S → R → S) : Prop :=
  ∀ s r, physical s → 0 < prob s r → clock (after s r) = clock s

/-! ## 14.7　限定的統合と監査 -/

theorem ch14_measurement_certificate :
    Ch14PureComplete ch14ModeK ∧ Ch14PureComplete ch14FringeK ∧
    Ch14Complete ch14ModeK ∧ Ch14Complete ch14FringeK ∧ Ch5InnerPreserving ch14Copy ∧
    (∀ u : TemporalAmplitude (Fin 2), ∀ r,
      totalWeight (ch14RecordBranch (ch14Copy (ch14Blank u)) r) = bornWeight u r) ∧
    (∀ q : Fin 2 → ℝ, q 0 ≠ q 1 → ¬ Ch5Selection q (ch14FringeK 0)) :=
  ⟨ch14_mode_complete, ch14_fringe_complete, ch14_mode_mixed_complete,
    ch14_fringe_mixed_complete, ch14_copy_inner, ch14_copy_probability, ch14_fringe_selection_obstruction⟩

#print axioms ch14_probability_bounds
#print axioms ch14_conditional_normalized
#print axioms ch14_conditional_born
#print axioms ch14_zero_branch
#print axioms ch14_sandwich_outer
#print axioms ch14_sandwich_hermitian
#print axioms ch14_sandwich_quadratic
#print axioms ch14_sandwich_positive
#print axioms ch14_extended_positive
#print axioms ch14_effect_probability
#print axioms ch14_effect_positive
#print axioms ch14_mixed_pure_probability
#print axioms ch14_mixed_probability_nonneg
#print axioms ch14_mixed_probability_sum
#print axioms ch14_complete_pure
#print axioms ch14_nonselective_normalized
#print axioms ch14_nonselective_hermitian
#print axioms ch14_nonselective_positive
#print axioms ch14_nonselective_extended_positive
#print axioms ch14_mixed_conditional_state
#print axioms ch14_mode_probability
#print axioms ch14_fringe_probability
#print axioms ch14_mode_complete
#print axioms ch14_fringe_complete
#print axioms ch14_fringe_repeat_certain
#print axioms ch14_mode_dephase
#print axioms ch14_mode_mixed_complete
#print axioms ch14_fringe_mixed_complete
#print axioms ch14_branch_constraint
#print axioms ch14_fringe_selection_obstruction
#print axioms ch14_closed_branch_blind
#print axioms ch14_closed_fringe_impossible
#print axioms ch14_copy_inner
#print axioms ch14_copy_involution
#print axioms ch14_copy_records
#print axioms ch14_copy_vector_charge
#print axioms ch14_copy_probability
#print axioms ch14_copy_reduced
#print axioms ch14_record_dephase
#print axioms ch14_copy_record_normalized
#print axioms ch14_copy_vector_sector
#print axioms ch14_exchange_record_example
#print axioms ch14_measurement_certificate

end TemporalReconstruction
