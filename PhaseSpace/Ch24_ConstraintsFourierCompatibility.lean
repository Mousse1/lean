module

public import PhaseSpace.Ch23_FiniteFourierCorrespondence

/-!
# 第二十四章　制約・保存量と量子状態表現の整合性

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第23章の具体的な Fourier 行列と両側逆・内積保存を利用する。

1. 有限行列の共役移送と期待値・密度行列・全保存量セクターの保存。
2. 独立に対角とした二つの観測量が Fourier で整合するための障害。
3. 質量殻の核を像部分空間に移し、固定位置測定の圧縮効果を構成。
4. 二モードで独立に定義した符号作用と交換作用の対応。

保存量を共役移送するだけでは物理的な同定ではない。全成分が非零の
Fourier 行列で両表示の対角性を要求する結果は全状態空間での作用の
一致についての定理。制約部分空間のみでの一致には適用しない。
位置効果の完全性は測定 instrument の保存的な物理実装を保証しない。
位置・時間のどちらに不確定性が由来するかは仮定しない。

実行：lake build +PhaseSpace.Ch24_ConstraintsFourierCompatibility
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 24.1　有限行列の合成と共役移送
第25章で測定分岐・履歴の移送を行うためにも使用できる。 -/

theorem ch24_apply_ext {I : Type} [Fintype I] (A B : Ch2Matrix I)
    (h : ∀ u, ch5Apply A u = ch5Apply B u) : A = B := by
  funext i j
  calc
    A i j = ch5Apply A (basisAmplitude j) i := (ch5_apply_basis A i j).symm
    _ = ch5Apply B (basisAmplitude j) i := congrFun (h (basisAmplitude j)) i
    _ = B i j := ch5_apply_basis B i j

theorem ch24_apply_zero {I : Type} [Fintype I] (A : Ch2Matrix I) :
    ch5Apply A 0 = 0 := by
  funext i
  simp [ch5Apply]

theorem ch24_compose_assoc {I : Type} [Fintype I] (A B C : Ch2Matrix I) :
    ch23Compose (ch23Compose A B) C = ch23Compose A (ch23Compose B C) := by
  apply ch24_apply_ext
  intro u
  simp only [ch23_apply_compose]

theorem ch24_compose_identity_left {I : Type} [Fintype I] (A : Ch2Matrix I) :
    ch23Compose ch23Identity A = A := by
  apply ch24_apply_ext
  intro u
  rw [ch23_apply_compose, ch23_apply_identity]

theorem ch24_compose_identity_right {I : Type} [Fintype I] (A : Ch2Matrix I) :
    ch23Compose A ch23Identity = A := by
  apply ch24_apply_ext
  intro u
  rw [ch23_apply_compose, ch23_apply_identity]

theorem ch24_adjoint_involution {I : Type} (A : Ch2Matrix I) :
    ch23Adjoint (ch23Adjoint A) = A := by
  funext i j
  simp [ch23Adjoint]

theorem ch24_adjoint_compose {I : Type} [Fintype I]
    (A B : Ch2Matrix I) :
    ch23Adjoint (ch23Compose A B) =
      ch23Compose (ch23Adjoint B) (ch23Adjoint A) := by
  funext i j
  unfold ch23Adjoint ch23Compose
  simp only [star_sum, star_mul]

/-- 第14章の K A K† と第23章の行列積の定義が一致する。 -/
theorem ch24_sandwich_compose {I : Type} [Fintype I] (K A : Ch2Matrix I) :
    ch14Sandwich K A = ch23Compose (ch23Compose K A) (ch23Adjoint K) := by
  funext i j
  unfold ch14Sandwich ch23Compose ch23Adjoint
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- 実部と有限和の交換。複素 trace の実部を使う既存定義と整合。 -/
theorem ch24_re_sum {I : Type} (s : Finset I) (f : I → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Complex.add_re, ih]

theorem ch24_trace_cyclic {I : Type} [Fintype I] (A B : Ch2Matrix I) :
    ch2Trace (ch23Compose A B) = ch2Trace (ch23Compose B A) := by
  unfold ch2Trace ch23Compose
  simp only [ch24_re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

/-- W による演算子・密度行列の共役移送。W が unitary かは別に検査する。 -/
def ch24Transport {I : Type} [Fintype I] (W A : Ch2Matrix I) : Ch2Matrix I :=
  ch14Sandwich W A

theorem ch24_transport_apply {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (v : TemporalAmplitude I) :
    ch5Apply (ch24Transport W A) v =
      ch5Apply W (ch5Apply A (ch5Apply (ch23Adjoint W) v)) := by
  unfold ch24Transport
  rw [ch24_sandwich_compose, ch23_apply_compose, ch23_apply_compose]

theorem ch24_transport_intertwine {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity) (u : TemporalAmplitude I) :
    ch5Apply (ch24Transport W A) (ch5Apply W u) = ch5Apply W (ch5Apply A u) := by
  rw [ch24_transport_apply, ← ch23_apply_compose (ch23Adjoint W) W u,
    hW, ch23_apply_identity]

theorem ch24_transport_trace {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity) :
    ch2Trace (ch24Transport W A) = ch2Trace A := by
  unfold ch24Transport
  rw [ch24_sandwich_compose, ch24_trace_cyclic (ch23Compose W A) (ch23Adjoint W),
    ← ch24_compose_assoc, hW, ch24_compose_identity_left]

theorem ch24_transport_positive {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hA : Ch14Positive A) : Ch14Positive (ch24Transport W A) :=
  ch14_sandwich_positive W A hA

theorem ch24_transport_hermitian {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hA : Ch14Hermitian A) : Ch14Hermitian (ch24Transport W A) :=
  ch14_sandwich_hermitian W A hA

theorem ch24_transport_quadratic {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity) (u : TemporalAmplitude I) :
    ch2Quadratic (ch24Transport W A) (ch5Apply W u) = ch2Quadratic A u := by
  unfold ch24Transport
  rw [ch14_sandwich_quadratic]
  change ch2Quadratic A (ch5Apply (ch23Adjoint W) (ch5Apply W u)) = _
  rw [← ch23_apply_compose, hW, ch23_apply_identity]

theorem ch24_transport_inverse {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity) :
    ch24Transport (ch23Adjoint W) (ch24Transport W A) = A := by
  apply ch24_apply_ext
  intro u
  rw [ch24_transport_apply, ch24_adjoint_involution, ch24_transport_intertwine W A hW,
    ← ch23_apply_compose, hW, ch23_apply_identity]

/-- 同一の W で移送した演算子の積は移送と可換。 -/
theorem ch24_transport_compose {I : Type} [Fintype I] (W A B : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity) :
    ch24Transport W (ch23Compose A B) =
      ch23Compose (ch24Transport W A) (ch24Transport W B) := by
  apply ch24_apply_ext
  intro v
  let u := ch5Apply (ch23Adjoint W) v
  have hv : ch5Apply W u = v := by
    dsimp [u]
    rw [← ch23_apply_compose, hV, ch23_apply_identity]
  rw [← hv]
  simp only [ch24_transport_intertwine W (ch23Compose A B) hW,
    ch23_apply_compose, ch24_transport_intertwine W B hW,
    ch24_transport_intertwine W A hW]

/-! ## 24.2　一般 Fourier 表示での許容状態と保存量 -/

def ch24Diagonal {I : Type} (q : I → ℝ) : Ch2Matrix I := by
  classical
  exact fun i j => if i = j then (q i : ℂ) else 0

theorem ch24_diagonal_apply {I : Type} [Fintype I] (q : I → ℝ)
    (u : TemporalAmplitude I) : ch5Apply (ch24Diagonal q) u = ch5DiagonalAction q u := by
  classical
  have hd : ∀ i j, i ≠ j → ch24Diagonal q i j = 0 := by
    intro i j hij
    simp [ch24Diagonal, hij]
  rw [ch22_diagonal_apply _ hd]
  funext i
  simp [ch24Diagonal, ch22PhaseAction, ch5DiagonalAction]

theorem ch24_quadratic_inner {I : Type} [Fintype I] (A : Ch2Matrix I)
    (u : TemporalAmplitude I) : ch2Quadratic A u = temporalInner u (ch5Apply A u) := by
  unfold ch2Quadratic temporalInner ch5Apply
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def ch24FourierOperator (d n : ℕ) (A : Ch2Matrix (Ch4Grid d n)) :
    Ch2Matrix (Ch4Grid d n) := ch24Transport (ch23FourierMatrix d n) A

def ch24FourierCharge (d n : ℕ) (q : Ch4Grid d n → ℝ) : Ch2Matrix (Ch4Grid d n) :=
  ch24FourierOperator d n (ch24Diagonal q)

theorem ch24_fourier_operator_action (d n : ℕ) (A : Ch2Matrix (Ch4Grid d n))
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch5Apply (ch24FourierOperator d n A) (ch23Fourier d n u) =
      ch23Fourier d n (ch5Apply A u) :=
  ch24_transport_intertwine _ A (ch23_adjoint_left d n) u

theorem ch24_fourier_charge_action (d n : ℕ) (q : Ch4Grid d n → ℝ)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch5Apply (ch24FourierCharge d n q) (ch23Fourier d n u) =
      ch23Fourier d n (ch5DiagonalAction q u) := by
  unfold ch24FourierCharge
  rw [ch24_fourier_operator_action, ch24_diagonal_apply]

/-- C は第5章の質量殻制約値を含む任意の実対角制約。 -/
theorem ch24_fourier_kernel_iff (d n : ℕ) (C : Ch4Grid d n → ℝ)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch5Apply (ch24FourierCharge d n C) (ch23Fourier d n u) = 0 ↔
      ch5DiagonalAction C u = 0 := by
  rw [ch24_fourier_charge_action]
  constructor
  · intro h
    apply (ch23FourierEquiv d n).injective
    change ch23Fourier d n (ch5DiagonalAction C u) = ch23Fourier d n 0
    rw [h]
    exact (ch24_apply_zero (ch23FourierMatrix d n)).symm
  · intro h
    rw [h]
    exact ch24_apply_zero _

theorem ch24_fourier_expectation (d n : ℕ) (q : Ch4Grid d n → ℝ)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    (ch2Quadratic (ch24FourierCharge d n q) (ch23Fourier d n u)).re =
      ch5Expectation q u := by
  unfold ch5Expectation
  rw [ch24_quadratic_inner, ch24_fourier_charge_action, ch23_fourier_inner d n]

/-- 固定した物理量を保存する操作は、移送した表示でも同じ保存則を満たす。
    ここでは相互作用の行列を独立に導出したのではない。 -/
theorem ch24_fourier_selection_commutes (d n : ℕ) (q : Ch4Grid d n → ℝ)
    (A : Ch2Matrix (Ch4Grid d n)) (hs : Ch5Selection q A)
    (v : TemporalAmplitude (Ch4Grid d n)) :
    ch5Apply (ch24FourierCharge d n q) (ch5Apply (ch24FourierOperator d n A) v) =
      ch5Apply (ch24FourierOperator d n A) (ch5Apply (ch24FourierCharge d n q) v) := by
  rw [← ch23_fourier_inverse d n v]
  simp only [ch24_fourier_operator_action, ch24_fourier_charge_action,
    ch5_selection_commutes q A hs]

theorem ch24_fourier_sector_conserved (d n : ℕ) (q : Ch4Grid d n → ℝ) (r : ℝ)
    (A : Ch2Matrix (Ch4Grid d n)) (hs : Ch5Selection q A)
    (hU : Ch5InnerPreserving (ch5Apply A)) (u : TemporalAmplitude (Ch4Grid d n)) :
    (ch2Quadratic (ch24FourierCharge d n (ch5SectorIndicator q r))
      (ch5Apply (ch24FourierOperator d n A) (ch23Fourier d n u))).re =
    (ch2Quadratic (ch24FourierCharge d n (ch5SectorIndicator q r))
      (ch23Fourier d n u)).re := by
  simp only [ch24_fourier_operator_action, ch24_fourier_expectation]
  exact ch5_sector_weight_preserved q r A hU hs u

/-! ## 24.3　独立に定めた両対角観測量の障害
Fourier の全行列要素は非零。両表示で対角であることを要求すれば
各行・各列の固有値が等しくなる。 -/

theorem ch24_independent_diagonal_iff (d n : ℕ) (q r : Ch4Grid d n → ℝ) :
    (∀ u, ch5DiagonalAction r (ch23Fourier d n u) =
      ch23Fourier d n (ch5DiagonalAction q u)) ↔ ∀ i j, r i = q j := by
  constructor
  · intro h i j
    have he := congrFun (h (basisAmplitude j)) i
    change (r i : ℂ) * ch5Apply (ch23FourierMatrix d n) (basisAmplitude j) i =
      ch5Apply (ch23FourierMatrix d n) (ch5DiagonalAction q (basisAmplitude j)) i at he
    rw [ch5_apply_basis, ch5_apply_diagonal_basis] at he
    have hp : ((r i : ℂ)-(q j : ℂ))*ch23FourierMatrix d n i j = 0 := by
      linear_combination he
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (ch23_matrix_ne_zero d n i j))
    exact_mod_cast hc
  · intro h u
    funext i
    change (r i : ℂ)*(∑ j, ch23FourierMatrix d n i j * u j) =
      ∑ j, ch23FourierMatrix d n i j * ((q j : ℂ)*u j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h i j]
    ring

theorem ch24_independent_diagonal_constant (d n : ℕ) (q r : Ch4Grid d n → ℝ)
    (h : ∀ u, ch5DiagonalAction r (ch23Fourier d n u) =
      ch23Fourier d n (ch5DiagonalAction q u)) :
    ∃ c : ℝ, (∀ i, q i = c) ∧ (∀ i, r i = c) := by
  let j0 : Ch4Grid d n := fun _ => 0
  have he := (ch24_independent_diagonal_iff d n q r).mp h
  refine ⟨r j0, fun i => (he j0 i).symm, ?_⟩
  intro i
  exact (he i j0).trans (he j0 j0).symm

/-- 二モードの非定数保存量の例。Z と X は第9章で独立に定義した作用。
    H Z = X H であり、物理的なエネルギーとの同定ではない。 -/
theorem ch24_independent_binary_charge (u : TemporalAmplitude (Fin 2)) :
    ch23Hadamard (ch9Z u) = ch9X (ch23Hadamard u) := ch23_hadamard_z u

/-! ## 24.4　質量殻部分空間の射影と固定位置効果 -/

def ch24ShellProject {I : Type} (C : I → ℝ) : Ch2Matrix I :=
  ch24Diagonal (ch5SectorIndicator C 0)

theorem ch24_shell_project_fixed {I : Type} [Fintype I] (C : I → ℝ)
    (u : TemporalAmplitude I) : ch5Apply (ch24ShellProject C) u = u ↔
      ch5DiagonalAction C u = 0 := by
  classical
  unfold ch24ShellProject
  rw [ch24_diagonal_apply, ch5_diagonal_kernel_iff]
  constructor
  · intro h i hi
    have he := congrFun h i
    simpa [ch5DiagonalAction, ch5SectorIndicator, hi] using he.symm
  · intro h
    funext i
    by_cases hi : C i = 0
    · simp [ch5DiagonalAction, ch5SectorIndicator, hi]
    · simp [ch5DiagonalAction, ch5SectorIndicator, hi, h i hi]

theorem ch24_shell_project_idempotent {I : Type} [Fintype I] (C : I → ℝ) :
    ch23Compose (ch24ShellProject C) (ch24ShellProject C) = ch24ShellProject C := by
  classical
  apply ch24_apply_ext
  intro u
  rw [ch23_apply_compose]
  unfold ch24ShellProject
  simp only [ch24_diagonal_apply]
  funext i
  by_cases hi : C i = 0 <;> simp [ch5DiagonalAction, ch5SectorIndicator, hi]

theorem ch24_shell_project_hermitian {I : Type} (C : I → ℝ) :
    Ch14Hermitian (ch24ShellProject C) := by
  classical
  intro i j
  by_cases h : i = j
  · subst j
    simp [ch24ShellProject, ch24Diagonal]
  · simp [ch24ShellProject, ch24Diagonal, h, Ne.symm h]

def ch24FourierProject (d n : ℕ) (C : Ch4Grid d n → ℝ) : Ch2Matrix (Ch4Grid d n) :=
  ch24FourierOperator d n (ch24ShellProject C)

theorem ch24_fourier_project_idempotent (d n : ℕ) (C : Ch4Grid d n → ℝ) :
    ch23Compose (ch24FourierProject d n C) (ch24FourierProject d n C) =
      ch24FourierProject d n C := by
  unfold ch24FourierProject ch24FourierOperator
  rw [← ch24_transport_compose _ _ _ (ch23_adjoint_left d n) (ch23_adjoint_right d n),
    ch24_shell_project_idempotent]

theorem ch24_fourier_project_hermitian (d n : ℕ) (C : Ch4Grid d n → ℝ) :
    Ch14Hermitian (ch24FourierProject d n C) :=
  ch24_transport_hermitian _ _ (ch24_shell_project_hermitian C)

theorem ch24_fourier_project_fixed (d n : ℕ) (C : Ch4Grid d n → ℝ)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch5Apply (ch24FourierProject d n C) (ch23Fourier d n u) = ch23Fourier d n u ↔
      ch5DiagonalAction C u = 0 := by
  unfold ch24FourierProject
  rw [ch24_fourier_operator_action, ← ch24_shell_project_fixed C u]
  exact ⟨fun h => (ch23FourierEquiv d n).injective h, fun h => congrArg (ch23Fourier d n) h⟩

/-- 位置測定は出力基底から独立に固定。圧縮効果は Π |r⟩⟨r| Π†。
    Π が自己共役射影なら Π |r⟩⟨r| Π である。 -/
def ch24CompressedEffect {I : Type} [Fintype I] (P : Ch2Matrix I) (r : I) : Ch2Matrix I :=
  ch14Sandwich P (ch2Outer (basisAmplitude r))

theorem ch24_compressed_positive {I : Type} [Fintype I] (P : Ch2Matrix I) (r : I) :
    Ch14Positive (ch24CompressedEffect P r) :=
  ch14_sandwich_positive _ _ (ch2_outer_positive (basisAmplitude r))

theorem ch24_compressed_hermitian {I : Type} [Fintype I] (P : Ch2Matrix I) (r : I) :
    Ch14Hermitian (ch24CompressedEffect P r) :=
  ch14_sandwich_hermitian _ _ (ch2_outer_hermitian (basisAmplitude r))

theorem ch24_adjoint_of_hermitian {I : Type} (P : Ch2Matrix I) (hP : Ch14Hermitian P) :
    ch14Adjoint P = P := by
  funext i j
  exact hP i j

theorem ch24_inner_basis_right {I : Type} [Fintype I] (u : TemporalAmplitude I) (r : I) :
    temporalInner u (basisAmplitude r) = star (u r) := by
  classical
  unfold temporalInner
  calc
    _ = ∑ i : I, if i = r then star (u r) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = r
      · subst i
        simp [basisAmplitude]
      · simp [basisAmplitude, h]
    _ = _ := by simp

/-- 圧縮効果の確率は射影後の位置確率。既に許容部分空間にある状態なら
    元の固定位置測定と同じ確率を与える。 -/
theorem ch24_compressed_read {I : Type} [Fintype I] (P : Ch2Matrix I)
    (hP : Ch14Hermitian P) (u : TemporalAmplitude I) (r : I) :
    (ch2Quadratic (ch24CompressedEffect P r) u).re = bornWeight (ch5Apply P u) r := by
  unfold ch24CompressedEffect
  rw [ch14_sandwich_quadratic, ch24_adjoint_of_hermitian P hP, ch2_outer_quadratic,
    ch24_inner_basis_right, ch2_mul_star_self, Complex.ofReal_re]
  simp [bornWeight]

theorem ch24_compressed_complete {I : Type} [Fintype I] (P : Ch2Matrix I)
    (hP : Ch14Hermitian P) (hP2 : ch23Compose P P = P) (u : TemporalAmplitude I) :
    (∑ r, (ch2Quadratic (ch24CompressedEffect P r) u).re) = (ch2Quadratic P u).re := by
  simp_rw [ch24_compressed_read P hP u]
  change totalWeight (ch5Apply P u) = _
  have ha : ch23Adjoint P = P := ch24_adjoint_of_hermitian P hP
  have h : temporalInner (ch5Apply P u) (ch5Apply P u) = temporalInner u (ch5Apply P u) := by
    rw [ch23_adjoint_inner, ha, ← ch23_apply_compose, hP2]
  rw [temporalInner_self, ← ch24_quadratic_inner] at h
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

/-- Fourier 後の質量殻許容状態について正の位置効果が確率1に規格化。
    結果を生む相互作用が全共役量を保つかは別途検証する。 -/
theorem ch24_shell_position_povm (d n : ℕ) (C : Ch4Grid d n → ℝ)
    (u : TemporalAmplitude (Ch4Grid d n)) (hu : IsNormalized u)
    (hC : ch5DiagonalAction C u = 0) :
    (∀ r, Ch14Positive (ch24CompressedEffect (ch24FourierProject d n C) r)) ∧
    (∀ r, (ch2Quadratic (ch24CompressedEffect (ch24FourierProject d n C) r)
      (ch23Fourier d n u)).re = bornWeight (ch23Fourier d n u) r) ∧
    (∑ r, (ch2Quadratic (ch24CompressedEffect (ch24FourierProject d n C) r)
      (ch23Fourier d n u)).re) = 1 := by
  have hp := (ch24_fourier_project_fixed d n C u).mpr hC
  have he (r : Ch4Grid d n) :
      (ch2Quadratic (ch24CompressedEffect (ch24FourierProject d n C) r)
        (ch23Fourier d n u)).re = bornWeight (ch23Fourier d n u) r := by
    rw [ch24_compressed_read _ (ch24_fourier_project_hermitian d n C), hp]
  refine ⟨fun r => ch24_compressed_positive _ r, he, ?_⟩
  simp_rw [he]
  change totalWeight (ch23Fourier d n u) = 1
  rw [ch23_fourier_weight]
  exact hu

/-! ## 24.5　圧縮効果は一般には射影でない：二モードの例
P = (1/2) [[1,1],[1,1]] は rank-one の直交射影。
位置 0 の圧縮効果は P/2、従って E_0² ≠ E_0。
これは独立の具体例であり、一般格子と Fin 2 の添字同値は不要。 -/

def ch24HalfProject : Ch2Matrix (Fin 2) := fun _ _ => 1/2

theorem ch24_half_projector :
    Ch14Hermitian ch24HalfProject ∧
    ch23Compose ch24HalfProject ch24HalfProject =
      ch24HalfProject := by
  constructor
  · intro i j
    norm_num [ch24HalfProject, star_div]
  · funext i j
    norm_num [ch23Compose, ch24HalfProject, Fin.sum_univ_two]

theorem ch24_compressed_not_projector :
    ch23Compose (ch24CompressedEffect ch24HalfProject 0)
      (ch24CompressedEffect ch24HalfProject 0) ≠ ch24CompressedEffect ch24HalfProject 0 := by
  intro h
  have he := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  norm_num [ch23Compose, ch24CompressedEffect, ch14Sandwich, ch24HalfProject,
    ch2Outer, basisAmplitude, Fin.sum_univ_two, star_div] at he

/-! ## 24.6　公理依存監査と限界
次章では共役移送を全分岐に適用する。位置測定と移送された内部方向測定は
一般に異なる。保存量の移送だけから独立した物理的同定を主張しない。
六次元の曲がった計量、重力の動力学、連続極限はここでは扱わない。
以下は監査命令であり、実行結果ではない。
-/

#print axioms ch24_transport_apply
#print axioms ch24_transport_trace
#print axioms ch24_transport_positive
#print axioms ch24_transport_hermitian
#print axioms ch24_transport_quadratic
#print axioms ch24_transport_inverse
#print axioms ch24_transport_compose
#print axioms ch24_fourier_kernel_iff
#print axioms ch24_fourier_expectation
#print axioms ch24_fourier_selection_commutes
#print axioms ch24_fourier_sector_conserved
#print axioms ch24_independent_diagonal_iff
#print axioms ch24_independent_diagonal_constant
#print axioms ch24_independent_binary_charge
#print axioms ch24_fourier_project_idempotent
#print axioms ch24_fourier_project_hermitian
#print axioms ch24_fourier_project_fixed
#print axioms ch24_compressed_complete
#print axioms ch24_shell_position_povm
#print axioms ch24_compressed_not_projector
#print axioms ch24_adjoint_compose
#print axioms ch24_compose_assoc
#print axioms ch24_sandwich_compose
#print axioms ch24_trace_cyclic

end TemporalReconstruction
