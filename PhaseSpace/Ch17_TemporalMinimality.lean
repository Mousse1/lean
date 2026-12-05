module

public import PhaseSpace.Ch16_MultipartiteQuantumStatistics

/-!
# 第六部　必要性・同値性・再構成定理
# 第十七章　時間的構造の必要性・独立性・最小次元

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第1〜16章を継承する。独立した空間波動関数を基礎仮定に追加しない。

比較クラスを区別する。
* 3空間座標・d時間側座標とそれぞれの共役量を持つ余接型の成分数。
* 線形正準形式を保存する埋込み。時計専用の正準対を除く場合は別条件。
* 一つの非零線形時計を固定し、共通線形 lift で三方向の相対位相を再現する模型。
  このクラスでは d≥4 が必要。d=4 の十分性は線形代数のみであり、質量殻・
  相互作用・物理時計・観測同定を同時に満たすという主張ではない。
* 同一分解能 N の d 方向周期格子、独立な3組の有限 Weyl 関係。
  第3章の共通固有ベクトル等の条件の下で N³ の状態容量が必要。
* 一般の有限内部ラベルへの再配置。基底の再ラベルは内積・対角制約・
  行列作用・Born確率・Kraus更新を保つ。幾何学的局所性まで保つとは限らない。
  1本の有限ラベルに三方向の作用を移送できるが、通常の一次元最近接並進
  として全作用を実現したとは主張しない。

「12次元で再現可能」と「12次元が必要」は別命題。幾何学的な物理的同定、
連続極限、独立に較正された時計と観測量が必要性の主張には別途必要。
本章の Goal は未決仕様であって公理ではない。
実行：lake build +PhaseSpace.Ch17_TemporalMinimality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 17.1　座標・正準対・相空間次元を区別する -/

abbrev Ch17Time (d : ℕ) := Fin d → ℝ
abbrev Ch17Phase (d : ℕ) := (Vec3 × Ch17Time d) × (Vec3 × Ch17Time d)

def ch17PhaseDimension (d : ℕ) : ℕ := 2*(3+d)

theorem ch17_phase_finrank (d : ℕ) :
    Module.finrank ℝ (Ch17Phase d) = ch17PhaseDimension d := by
  simp [Ch17Phase, Ch17Time, Vec3, ch17PhaseDimension, Module.finrank_prod] <;> omega

theorem ch17_phase_dim_one : ch17PhaseDimension 1 = 8 := by
  norm_num [ch17PhaseDimension]

theorem ch17_phase_dim_two : ch17PhaseDimension 2 = 10 := by
  norm_num [ch17PhaseDimension]

theorem ch17_phase_dim_three : ch17PhaseDimension 3 = 12 := by
  norm_num [ch17PhaseDimension]

theorem ch17_phase_dim_four : ch17PhaseDimension 4 = 14 := by
  norm_num [ch17PhaseDimension]

theorem ch17_original_phase_finrank : Module.finrank ℝ PhasePoint = 12 := by
  change Module.finrank ℝ (Ch17Phase 3) = 12
  rw [ch17_phase_finrank, ch17_phase_dim_three]

theorem ch17_phase_dim_injective : Function.Injective ch17PhaseDimension := by
  intro d e h
  unfold ch17PhaseDimension at h
  omega

theorem ch17_phase_dim_at_least_twelve (d : ℕ) :
    12 ≤ ch17PhaseDimension d ↔ 3 ≤ d := by
  unfold ch17PhaseDimension
  omega

/-- 成分数の下限：三正準対を線形かつ形式保存的に埋め込む場合。 -/
theorem ch17_canonical_pairs_bound (d : ℕ)
    (F : (Fin 6 → ℝ) →ₗ[ℝ] (Fin (2*d) → ℝ))
    (K : (Fin (2*d) → ℝ) → (Fin (2*d) → ℝ) → ℝ)
    (hz : ∀ y, K 0 y = 0) (hp : ∀ x y, K (F x) (F y) = ch3Canonical6 x y) :
    3 ≤ d := by
  have h := ch3_dimension_bound 6 (2*d) F ch3Canonical6 K hz
    ch3_canonical6_nondegenerate hp
  omega

/-- 時計に一正準対を専用化した残りだけを使う場合。 -/
theorem ch17_reserved_pair_bound (d : ℕ)
    (F : (Fin 6 → ℝ) →ₗ[ℝ] (Fin (2*(d-1)) → ℝ))
    (K : (Fin (2*(d-1)) → ℝ) → (Fin (2*(d-1)) → ℝ) → ℝ)
    (hz : ∀ y, K 0 y = 0) (hp : ∀ x y, K (F x) (F y) = ch3Canonical6 x y) :
    4 ≤ d := by
  have h := ch17_canonical_pairs_bound (d-1) F K hz hp
  omega

/-! ## 17.2　固定線形時計と三方向位相の容量 -/

/-- 相対位相の実数値が三方向を分離する条件。 -/
def Ch17Separates {I : Type} (p : I → Vec3) : Prop :=
  ∀ x, (∀ i j, dot3 (p i-p j) x = 0) → x = 0

/-- R は時間側の相対位相の線形汎関数を含む一般の候補。
    ここでは零での値と共通 lift のみを利用する。 -/
def Ch17RelativeLift {I : Type} {d : ℕ} (p : I → Vec3)
    (R : I → I → Ch17Time d → ℝ) (F : Vec3 →ₗ[ℝ] Ch17Time d) : Prop :=
  ∀ i j x, R i j (F x) = dot3 (p i-p j) x

theorem ch17_relative_lift_injective {I : Type} {d : ℕ} (p : I → Vec3)
    (R : I → I → Ch17Time d → ℝ) (F : Vec3 →ₗ[ℝ] Ch17Time d)
    (hz : ∀ i j, R i j 0 = 0) (hs : Ch17Separates p)
    (hp : Ch17RelativeLift p R F) : Function.Injective F := by
  intro x y hxy
  have h : F (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  apply sub_eq_zero.mp
  apply hs
  intro i j
  have he := hp i j (x-y)
  rw [h, hz i j] at he
  exact he.symm

theorem ch17_lift_dimension_bound (d : ℕ) (F : Vec3 →ₗ[ℝ] Ch17Time d)
    (hi : Function.Injective F) : 3 ≤ d := by
  simpa [Vec3, Ch17Time] using F.finrank_le_finrank_of_injective hi

/-- 四成分を時計成分と三成分に分ける補助写像。 -/
def ch17Tail (x : Ch17Time 4) : Vec3 := fun i => x i.succ

def ch17Augment {d : ℕ} (F : Vec3 →ₗ[ℝ] Ch17Time d) (w : Ch17Time d) :
    Ch17Time 4 →ₗ[ℝ] Ch17Time d where
  toFun := fun x => F (ch17Tail x) + x 0 • w
  map_add' := by
    intro x y
    change F (ch17Tail x + ch17Tail y) + (x 0+y 0) • w =
      (F (ch17Tail x)+x 0 • w)+(F (ch17Tail y)+y 0 • w)
    rw [map_add, add_smul]
    abel
  map_smul' := by
    intro r x
    change F (r • ch17Tail x) + (r*x 0) • w = r • (F (ch17Tail x)+x 0 • w)
    rw [map_smul, smul_add, smul_smul]

/-- 非零時計の較正方向 w と、時計を固定する3方向を独立に取る。 -/
theorem ch17_fixed_clock_bound (d : ℕ) (F : Vec3 →ₗ[ℝ] Ch17Time d)
    (read : Ch17Time d →ₗ[ℝ] ℝ) (w : Ch17Time d) (hw : read w = 1)
    (hf : ∀ x, read (F x) = 0) (hi : Function.Injective F) : 4 ≤ d := by
  have hinj : Function.Injective (ch17Augment F w) := by
    intro x y h
    change F (ch17Tail x)+x 0 • w = F (ch17Tail y)+y 0 • w at h
    have hr := congrArg (fun z => read z) h
    have h0 : x 0 = y 0 := by
      simp only [map_add, map_smul, hf, hw, smul_eq_mul, mul_one, zero_add] at hr
      exact hr
    rw [h0] at h
    have ht : ch17Tail x = ch17Tail y := hi (add_right_cancel h)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun ht j
  simpa [Ch17Time] using (ch17Augment F w).finrank_le_finrank_of_injective hinj

theorem ch17_fixed_relative_bound {I : Type} (d : ℕ) (p : I → Vec3)
    (R : I → I → Ch17Time d → ℝ) (F : Vec3 →ₗ[ℝ] Ch17Time d)
    (read : Ch17Time d →ₗ[ℝ] ℝ) (w : Ch17Time d) (hw : read w = 1)
    (hf : ∀ x, read (F x) = 0) (hz : ∀ i j, R i j 0 = 0)
    (hs : Ch17Separates p) (hp : Ch17RelativeLift p R F) : 4 ≤ d :=
  ch17_fixed_clock_bound d F read w hw hf (ch17_relative_lift_injective p R F hz hs hp)

theorem ch17_fixed_three_obstruction {I : Type} (n : Vec3) (hn : Ch6UnitDirection n)
    (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3) (hf : ∀ x, dot3 n (F x) = 0)
    (hs : Ch17Separates p) : ¬ Ch7RelativeTransfer p E F :=
  ch7_three_direction_obstruction n hn p E F hf hs

/-- d=4 の線形比較例。時計を固定した3方向を構成するだけである。 -/
def ch17Lift4 : Vec3 →ₗ[ℝ] Ch17Time 4 where
  toFun := fun x => Fin.cases 0 x
  map_add' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : ℝ) = 0+0
      norm_num
    · simp [Fin.cases_succ, Pi.add_apply]
  map_smul' := by
    intro r x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : ℝ) = r*0
      ring
    · simp [Fin.cases_succ, Pi.smul_apply, smul_eq_mul]

theorem ch17_lift4_clock (x : Vec3) : ch17Lift4 x 0 = 0 := by
  simp [ch17Lift4]

theorem ch17_lift4_tail (x : Vec3) : ch17Tail (ch17Lift4 x) = x := by
  funext i
  simp [ch17Tail, ch17Lift4, Fin.cases_succ]

theorem ch17_lift4_injective : Function.Injective ch17Lift4 := by
  intro x y h
  have he := congrArg ch17Tail h
  simpa only [ch17_lift4_tail] using he

theorem ch17_lift4_relative {I : Type} (p : I → Vec3) :
    Ch17RelativeLift p
      (fun i j t => dot3 (p i-p j) (ch17Tail t))
      ch17Lift4 := by
  intro i j x
  change dot3 (p i-p j) (ch17Tail (ch17Lift4 x)) =
    dot3 (p i-p j) x
  rw [ch17_lift4_tail]

/-! ## 17.3　同一分解能の有限格子と Weyl 容量 -/

theorem ch17_grid_capacity (d n : ℕ) :
    Module.finrank ℂ (TemporalAmplitude (Ch4Grid d n)) = (n+1)^d :=
  ch4_grid_finrank d n

theorem ch17_grid_lower_capacity (d n : ℕ) (hd : d < 3) (hn : 1 ≤ n) :
    ¬ (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid d n)) := by
  rw [ch17_grid_capacity]
  intro h
  have hle : (n+1)^d ≤ (n+1)^2 := by
    interval_cases d
    · simp only [pow_zero, pow_two]
      have hp : 0 < (n+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
      omega
    · simp only [pow_one, pow_two]
      have hp := Nat.mul_le_mul_left (n+1) (show 1 ≤ n+1 by omega)
      simpa only [Nat.mul_one] using hp
    · exact le_rfl
  exact ch3_square_capacity_insufficient (n+1) (by omega) (le_trans h hle)

theorem ch17_grid_minimum (d n : ℕ) (hn : 1 ≤ n)
    (h : (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid d n))) : 3 ≤ d := by
  by_contra hn'
  exact ch17_grid_lower_capacity d n (by omega) hn h

theorem ch17_grid_three_saturates (n : ℕ) :
    Module.finrank ℂ (TemporalAmplitude (Ch4Grid 3 n)) = (n+1)^3 :=
  ch4_three_grid_capacity n

/-- 第3章のWeyl容量定理を指定格子分解能に接続する。
    共通固有ベクトル、単位絶対値、内積保存等の条件を落とさない。 -/
theorem ch17_weyl_requires_three {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (d n : ℕ) (hn : 1 ≤ n)
    (hdim : Module.finrank ℂ H = (n+1)^d)
    (U V : Fin 3 → H →ₗ[ℂ] H) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hprim : Function.Injective (fun k : Fin (n+1) => ζ^k.val))
    (hU : ∀ i x y, inner ℂ (U i x) (U i y) = inner ℂ x y)
    (hV : ∀ i, Function.Injective (V i))
    (hUV : ∀ i j x, U i (V j x) = (if i=j then ζ else 1) • V j (U i x))
    (v : H) (hv : v ≠ 0) (eig : Fin 3 → ℂ) (heigNorm : ∀ i, ‖eig i‖ = 1)
    (heig : ∀ i, U i v = eig i • v) : 3 ≤ d := by
  have h := ch3_weyl_capacity (n+1) U V ζ hζ hprim hU hV hUV v hv eig heigNorm heig
  rw [hdim] at h
  apply ch17_grid_minimum d n hn
  rw [ch17_grid_capacity]
  exact h

/-! ## 17.4　有限内部ラベルへの厳密な移送 -/

/-- e はモード間の全単射。幾何学的局所性は含まない。 -/
def ch17Relabel {I J : Type} (e : I ≃ J) (u : TemporalAmplitude I) :
    TemporalAmplitude J := fun j => u (e.symm j)

def ch17Matrix {I J : Type} (e : I ≃ J) (A : Ch2Matrix I) : Ch2Matrix J :=
  fun j k => A (e.symm j) (e.symm k)

def ch17Spectrum {I J : Type} (e : I ≃ J) (q : I → ℝ) : J → ℝ :=
  fun j => q (e.symm j)

theorem ch17_relabel_inverse {I J : Type} (e : I ≃ J) (u : TemporalAmplitude I) :
    ch17Relabel e.symm (ch17Relabel e u) = u := by
  funext i
  simp [ch17Relabel]

theorem ch17_relabel_bijective
    {I J : Type} (e : I ≃ J) :
    Function.Bijective (ch17Relabel e) := by
  constructor
  · intro u v h
    have he := congrArg (ch17Relabel e.symm) h
    simpa only [ch17_relabel_inverse] using he
  · intro v
    refine ⟨ch17Relabel e.symm v, ?_⟩
    funext j
    simp [ch17Relabel]

theorem ch17_relabel_inner {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (u v : TemporalAmplitude I) :
    temporalInner (ch17Relabel e u) (ch17Relabel e v) = temporalInner u v := by
  unfold temporalInner ch17Relabel
  exact e.symm.bijective.sum_comp (fun i => star (u i)*v i)

theorem ch17_relabel_weight {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (u : TemporalAmplitude I) : totalWeight (ch17Relabel e u) = totalWeight u := by
  unfold totalWeight bornWeight ch17Relabel
  exact e.symm.bijective.sum_comp (fun i => ‖u i‖^2)

theorem ch17_relabel_normalized {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (u : TemporalAmplitude I) :
    IsNormalized (ch17Relabel e u) ↔ IsNormalized u := by
  change totalWeight (ch17Relabel e u) = 1 ↔ totalWeight u = 1
  rw [ch17_relabel_weight]

theorem ch17_relabel_born {I J : Type} (e : I ≃ J) (u : TemporalAmplitude I) (i : I) :
    bornWeight (ch17Relabel e u) (e i) = bornWeight u i := by
  simp [bornWeight, ch17Relabel]

theorem ch17_relabel_apply {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) (u : TemporalAmplitude I) :
    ch5Apply (ch17Matrix e A) (ch17Relabel e u) = ch17Relabel e (ch5Apply A u) := by
  funext j
  unfold ch5Apply ch17Matrix ch17Relabel
  exact e.symm.bijective.sum_comp (fun i => A (e.symm j) i*u i)

theorem ch17_relabel_diagonal {I J : Type} (e : I ≃ J) (q : I → ℝ) (u : TemporalAmplitude I) :
    ch5DiagonalAction (ch17Spectrum e q) (ch17Relabel e u) =
      ch17Relabel e (ch5DiagonalAction q u) := rfl

theorem ch17_relabel_constraint
    {I J : Type} (e : I ≃ J)
    (q : I → ℝ) (u : TemporalAmplitude I) :
    ch5DiagonalAction (ch17Spectrum e q)
      (ch17Relabel e u) = 0 ↔
      ch5DiagonalAction q u = 0 := by
  rw [ch17_relabel_diagonal]
  have hz :
      ch17Relabel e (0 : TemporalAmplitude I) = 0 := rfl
  rw [← hz]
  constructor
  · intro h
    exact (ch17_relabel_bijective e).1 h
  · intro h
    rw [h]

theorem ch17_relabel_expectation {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (q : I → ℝ) (u : TemporalAmplitude I) :
    ch5Expectation (ch17Spectrum e q) (ch17Relabel e u) = ch5Expectation q u := by
  unfold ch5Expectation
  rw [ch17_relabel_diagonal, ch17_relabel_inner]

theorem ch17_relabel_selection {I J : Type} (e : I ≃ J) (q : I → ℝ)
    (A : Ch2Matrix I) (h : Ch5Selection q A) : Ch5Selection (ch17Spectrum e q) (ch17Matrix e A) := by
  intro j k hjk
  exact h (e.symm j) (e.symm k) hjk

theorem ch17_relabel_outer {I J : Type} (e : I ≃ J) (u : TemporalAmplitude I) :
    ch2Outer (ch17Relabel e u) = ch17Matrix e (ch2Outer u) := rfl

theorem ch17_matrix_inverse {I J : Type} (e : I ≃ J) (A : Ch2Matrix I) :
    ch17Matrix e.symm (ch17Matrix e A) = A := by
  funext i j
  simp [ch17Matrix]

theorem ch17_relabel_trace {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) : ch2Trace (ch17Matrix e A) = ch2Trace A := by
  unfold ch2Trace ch17Matrix
  exact e.symm.bijective.sum_comp (fun i => (A i i).re)

theorem ch17_relabel_quadratic {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) (u : TemporalAmplitude I) :
    ch2Quadratic (ch17Matrix e A) (ch17Relabel e u) = ch2Quadratic A u := by
  unfold ch2Quadratic ch17Matrix ch17Relabel
  calc
    _ = ∑ j : J, ∑ i : I, star (u (e.symm j))*A (e.symm j) i*u i := by
      apply Finset.sum_congr rfl
      intro j _
      exact e.symm.bijective.sum_comp (fun i => star (u (e.symm j))*A (e.symm j) i*u i)
    _ = _ := e.symm.bijective.sum_comp (fun k => ∑ i : I, star (u k)*A k i*u i)

theorem ch17_relabel_effect {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) (u : TemporalAmplitude I) :
    ch8EffectWeight (ch17Matrix e A) (ch17Relabel e u) = ch8EffectWeight A u := by
  unfold ch8EffectWeight
  rw [ch17_relabel_quadratic]

theorem ch17_relabel_positive {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) (h : Ch14Positive A) : Ch14Positive (ch17Matrix e A) := by
  intro v
  obtain ⟨u, rfl⟩ := (ch17_relabel_bijective e).2 v
  rw [ch17_relabel_quadratic]
  exact h u

theorem ch17_relabel_hermitian {I J : Type} (e : I ≃ J) (A : Ch2Matrix I)
    (h : Ch14Hermitian A) : Ch14Hermitian (ch17Matrix e A) := by
  intro j k
  exact h (e.symm j) (e.symm k)

theorem ch17_relabel_free {I J : Type} (e : I ≃ J) (b : ModelParameters)
    (q : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch6SystemAmplitude b (ch17Spectrum e q) τ (ch17Relabel e u) =
      ch17Relabel e (ch6SystemAmplitude b q τ u) := rfl

theorem ch17_relabel_clock_read {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (b : ModelParameters) (k : I → ℝ) (r τ : ℝ) (u : TemporalAmplitude I) :
    ch6Read b (ch17Spectrum e k) r τ (ch17Relabel e u) =
      ch17Relabel e (ch6Read b k r τ u) := by
  funext j
  rw [ch6_read_formula]
  change (r : ℂ)*phase (k (e.symm j)*τ/b.hbar)*u (e.symm j) =
    ch6Read b k r τ u (e.symm j)
  rw [ch6_read_formula]

theorem ch17_relabel_complement {I J : Type} (e : I ≃ J)
    (q k : I → ℝ) (Q : ℝ) (h : Ch6Complementary q k Q) :
    Ch6Complementary (ch17Spectrum e q) (ch17Spectrum e k) Q := by
  intro j
  exact h (e.symm j)

theorem ch17_relabel_sandwich {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (K A : Ch2Matrix I) :
    ch14Sandwich (ch17Matrix e K) (ch17Matrix e A) = ch17Matrix e (ch14Sandwich K A) := by
  funext j l
  unfold ch14Sandwich ch17Matrix
  calc
    _ = ∑ k : J, ∑ i : I, K (e.symm j) (e.symm k)*A (e.symm k) i*star (K (e.symm l) i) := by
      apply Finset.sum_congr rfl
      intro k _
      exact e.symm.bijective.sum_comp (fun i => K (e.symm j) (e.symm k)*A (e.symm k) i*star (K (e.symm l) i))
    _ = _ := e.symm.bijective.sum_comp (fun k => ∑ i : I,
      K (e.symm j) k*A k i*star (K (e.symm l) i))

theorem ch17_relabel_mixed_probability {I J R : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (K : R → Ch2Matrix I) (r : R) (A : Ch2Matrix I) :
    ch14MixedProbability (fun s => ch17Matrix e (K s)) r (ch17Matrix e A) =
      ch14MixedProbability K r A := by
  unfold ch14MixedProbability
  rw [ch17_relabel_sandwich, ch17_relabel_trace]

theorem ch17_relabel_complete {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (e : I ≃ J) (K : R → Ch2Matrix I) (hK : Ch14Complete K) :
    Ch14Complete (fun r => ch17Matrix e (K r)) := by
  intro B
  let A := ch17Matrix e.symm B
  have hB : ch17Matrix e A = B := by
    simpa only [Equiv.symm_symm] using ch17_matrix_inverse e.symm B
  rw [← hB]
  have h : (∑ r, ch14MixedProbability (fun s => ch17Matrix e (K s)) r (ch17Matrix e A)) =
      ch2Trace (ch17Matrix e A) := by
    simp only [ch17_relabel_mixed_probability, ch17_relabel_trace]
    exact ch14_mixed_probability_sum K hK A
  unfold ch14MixedProbability at h
  simp_rw [ch14_sandwich_trace] at h
  exact h

theorem ch17_relabel_nonselective {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (e : I ≃ J) (K : R → Ch2Matrix I) (A : Ch2Matrix I) :
    ch14Nonselective (fun r => ch17Matrix e (K r)) (ch17Matrix e A) =
      ch17Matrix e (ch14Nonselective K A) := by
  funext i j
  unfold ch14Nonselective
  change (∑ r, ch14Sandwich (ch17Matrix e (K r)) (ch17Matrix e A) i j) =
    ∑ r, ch14Sandwich (K r) A (e.symm i) (e.symm j)
  simp only [ch17_relabel_sandwich, ch17Matrix]

theorem ch17_relabel_conditional {I J R : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (K : R → Ch2Matrix I) (r : R) (A : Ch2Matrix I) :
    ch14MixedConditional (fun s => ch17Matrix e (K s)) r (ch17Matrix e A) =
      ch17Matrix e (ch14MixedConditional K r A) := by
  unfold ch14MixedConditional
  rw [ch17_relabel_mixed_probability, ch17_relabel_sandwich] <;> rfl

/-! ## 17.5　三方向格子を一つの内部ラベルに符号化する反例 -/

def ch17Transport {I J : Type} (e : I ≃ J) (U : TemporalAmplitude I → TemporalAmplitude I) :
    TemporalAmplitude J → TemporalAmplitude J :=
  fun v => ch17Relabel e (U (ch17Relabel e.symm v))

theorem ch17_transport_intertwine {I J : Type} (e : I ≃ J)
    (U : TemporalAmplitude I → TemporalAmplitude I) (u : TemporalAmplitude I) :
    ch17Transport e U (ch17Relabel e u) = ch17Relabel e (U u) := by
  unfold ch17Transport
  rw [ch17_relabel_inverse]

theorem ch17_transport_inner {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (U : TemporalAmplitude I → TemporalAmplitude I) (hU : Ch5InnerPreserving U) :
    Ch5InnerPreserving (ch17Transport e U) := by
  intro u v
  unfold ch17Transport
  rw [ch17_relabel_inner, hU, ch17_relabel_inner]

theorem ch17_transport_weyl {I J : Type} (e : I ≃ J)
    (U V : TemporalAmplitude I → TemporalAmplitude I) (ξ : ℂ)
    (h : ∀ u, U (V u) = fun i => ξ*V (U u) i) (v : TemporalAmplitude J) :
    ch17Transport e U (ch17Transport e V v) =
      fun j => ξ*ch17Transport e V (ch17Transport e U v) j := by
  simp only [ch17Transport, ch17_relabel_inverse]
  rw [h] <;> rfl

theorem ch17_transport_commute {I J : Type} (e : I ≃ J)
    (U V : TemporalAmplitude I → TemporalAmplitude I)
    (h : ∀ u, U (V u) = V (U u)) (v : TemporalAmplitude J) :
    ch17Transport e U (ch17Transport e V v) = ch17Transport e V (ch17Transport e U v) := by
  simp only [ch17Transport, ch17_relabel_inverse]
  rw [h]

/-- N³ 個の内部成分への全単射。格子の局所近接関係は要求しない。 -/
def ch17FlatGrid (n : ℕ) : Ch4Grid 3 n ≃ Fin ((n+1)^3) :=
  Fintype.equivFinOfCardEq (ch4_grid_card 3 n)

def ch17FlatShift (n : ℕ) (a : Fin 3) :
    TemporalAmplitude (Fin ((n+1)^3)) → TemporalAmplitude (Fin ((n+1)^3)) :=
  ch17Transport (ch17FlatGrid n) (ch4GridShift (n:=n) a)

def ch17FlatModulate (n : ℕ) (a : Fin 3) :
    TemporalAmplitude (Fin ((n+1)^3)) → TemporalAmplitude (Fin ((n+1)^3)) :=
  ch17Transport (ch17FlatGrid n) (ch4GridModulate (n:=n) (ch4Root n) a)

theorem ch17_flat_shift_inner (n : ℕ) (a : Fin 3) : Ch5InnerPreserving (ch17FlatShift n a) :=
  ch17_transport_inner _ _ (ch9_grid_shift_inner a)

theorem ch17_flat_modulate_inner (n : ℕ) (a : Fin 3) : Ch5InnerPreserving (ch17FlatModulate n a) :=
  ch17_transport_inner _ _ (ch9_grid_modulate_inner _ (ch4_root_norm n) a)

theorem ch17_flat_weyl (n : ℕ) (a b : Fin 3) (v : TemporalAmplitude (Fin ((n+1)^3))) :
    ch17FlatShift n a (ch17FlatModulate n b v) = fun j =>
      (if a=b then ch4Root n else 1)*ch17FlatModulate n b (ch17FlatShift n a v) j :=
  ch17_transport_weyl _ _ _ _ (ch9_grid_root_weyl a b) v

theorem ch17_flat_shift_commute (n : ℕ) (a b : Fin 3)
    (v : TemporalAmplitude (Fin ((n+1)^3))) :
    ch17FlatShift n a (ch17FlatShift n b v) = ch17FlatShift n b (ch17FlatShift n a v) :=
  ch17_transport_commute _ _ _ (ch4_grid_shift_commute a b) v

theorem ch17_flat_modulate_commute (n : ℕ) (a b : Fin 3)
    (v : TemporalAmplitude (Fin ((n+1)^3))) :
    ch17FlatModulate n a (ch17FlatModulate n b v) =
      ch17FlatModulate n b (ch17FlatModulate n a v) :=
  ch17_transport_commute _ _ _ (ch4_grid_modulate_commute (ch4Root n) a b) v

theorem ch17_flat_capacity (n : ℕ) :
    Module.finrank ℂ (TemporalAmplitude (Fin ((n+1)^3))) = (n+1)^3 := by
  simp [TemporalAmplitude]

/-! ## 17.6　物理的必要性の未決仕様と限定的統合 -/

/-- adequate は独立に定めた物理的検査を通ること。単なる次元数ではない。 -/
def Ch17MinimalDimension (adequate : ℕ → Prop) (d : ℕ) : Prop :=
  adequate d ∧ ∀ k, k < d → ¬ adequate k

/-- 全ての観測を移送できる模型クラスでは再ラベルだけから幾何次元を識別できない。
    実際にどの模型が adequate かは第18・19章の課題。 -/
theorem ch17_minimality_unique (adequate : ℕ → Prop) (d e : ℕ)
    (hd : Ch17MinimalDimension adequate d) (he : Ch17MinimalDimension adequate e) : d = e := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact he.2 d hlt hd.1
  · exact hd.2 e hgt he.1

/-- 時計固定の線形比較クラス。物理的に適切な時計の存在は含まない。 -/
def Ch17FixedLiftCapacity (d : ℕ) : Prop :=
  ∃ (F : Vec3 →ₗ[ℝ] Ch17Time d) (read : Ch17Time d →ₗ[ℝ] ℝ) (w : Ch17Time d),
    read w = 1 ∧ (∀ x, read (F x) = 0) ∧ Function.Injective F

def ch17Read4 : Ch17Time 4 →ₗ[ℝ] ℝ where
  toFun := fun x => x 0
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem ch17_fixed_lift_minimal_four : Ch17MinimalDimension Ch17FixedLiftCapacity 4 := by
  constructor
  · refine ⟨ch17Lift4, ch17Read4, (fun _ => 1), rfl, ?_, ch17_lift4_injective⟩
    intro x
    exact ch17_lift4_clock x
  · intro d hd h
    obtain ⟨F, read, w, hw, hf, hi⟩ := h
    have he := ch17_fixed_clock_bound d F read w hw hf hi
    omega

/-- 容量だけを評価する制限クラスでは最小の格子方向数は3。 -/
theorem ch17_capacity_minimal_three
    (n : ℕ) (hn : 1 ≤ n) :
    Ch17MinimalDimension
      (fun d => (n+1)^3 ≤
        Module.finrank ℂ
          (TemporalAmplitude (Ch4Grid d n))) 3 := by
  constructor
  · change (n+1)^3 ≤
      Module.finrank ℂ
        (TemporalAmplitude (Ch4Grid 3 n))
    rw [ch17_grid_three_saturates]
  · intro d hd
    exact ch17_grid_lower_capacity d n hd hn

/-- 第十七章の限定的統合。三方向容量とラベルの幾何学的意味は別。 -/
theorem ch17_minimality_certificate (n : ℕ) (hn : 1 ≤ n) :
    Ch17MinimalDimension (fun d => (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid d n))) 3 ∧
    Module.finrank ℂ (TemporalAmplitude (Fin ((n+1)^3))) = (n+1)^3 ∧
    (∀ a, Ch5InnerPreserving (ch17FlatShift n a)) ∧
    (∀ a, Ch5InnerPreserving (ch17FlatModulate n a)) ∧
    (∀ (a b : Fin 3) (v : TemporalAmplitude (Fin ((n+1)^3))),
      ch17FlatShift n a (ch17FlatModulate n b v) = fun j =>
        (if a=b then ch4Root n else 1)*ch17FlatModulate n b (ch17FlatShift n a v) j) :=
  ⟨ch17_capacity_minimal_three n hn, ch17_flat_capacity n,
    ch17_flat_shift_inner n, ch17_flat_modulate_inner n, ch17_flat_weyl n⟩

#print axioms ch17_phase_finrank
#print axioms ch17_original_phase_finrank
#print axioms ch17_phase_dim_at_least_twelve
#print axioms ch17_canonical_pairs_bound
#print axioms ch17_reserved_pair_bound
#print axioms ch17_relative_lift_injective
#print axioms ch17_lift_dimension_bound
#print axioms ch17_fixed_clock_bound
#print axioms ch17_fixed_relative_bound
#print axioms ch17_fixed_three_obstruction
#print axioms ch17_lift4_relative
#print axioms ch17_grid_lower_capacity
#print axioms ch17_grid_minimum
#print axioms ch17_weyl_requires_three
#print axioms ch17_relabel_inner
#print axioms ch17_relabel_weight
#print axioms ch17_relabel_constraint
#print axioms ch17_relabel_expectation
#print axioms ch17_relabel_selection
#print axioms ch17_relabel_apply
#print axioms ch17_relabel_quadratic
#print axioms ch17_relabel_positive
#print axioms ch17_relabel_hermitian
#print axioms ch17_relabel_free
#print axioms ch17_relabel_clock_read
#print axioms ch17_relabel_complement
#print axioms ch17_relabel_sandwich
#print axioms ch17_relabel_mixed_probability
#print axioms ch17_relabel_conditional
#print axioms ch17_relabel_complete
#print axioms ch17_relabel_nonselective
#print axioms ch17_transport_weyl
#print axioms ch17_flat_weyl
#print axioms ch17_flat_shift_commute
#print axioms ch17_flat_modulate_commute
#print axioms ch17_fixed_lift_minimal_four
#print axioms ch17_capacity_minimal_three
#print axioms ch17_minimality_certificate

end TemporalReconstruction
