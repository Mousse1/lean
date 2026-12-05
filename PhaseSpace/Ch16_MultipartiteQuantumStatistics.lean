module

public import PhaseSpace.Ch15_DecoherenceArrow

/-!
# 第五部　量子測定・相関・統計的時間
# 第十六章　多粒子系・量子もつれ・量子統計

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
時間側の有限複合振幅を扱う。空間の独立な量子波動関数を導入しない。
テンソル積型の構成・局所測定・交換対称性の選択は比較模型の入力であり、
十二次元性から必然的に得られたとは主張しない。
* 区別可能な部分系の積と縮約、保存的相互作用による非積性。
* 完全な局所測定の非選択更新に対する他方の縮約状態の不変性。
* 有限決定論的局所隠れ変数模型（非負の共通重み）での CHSH 上限と、
  実対称な二値量子観測量による具体的な違反。測定独立性を仮定する。
* 同種粒子の二体交換対称・反対称部分空間と同一モード排除。
  スピン統計定理、一般多粒子Fock空間、物理的局所性は未証明。

実行：lake build +PhaseSpace.Ch16_MultipartiteQuantumStatistics
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 16.1　有限複合振幅と積状態 -/

def ch16Tensor {I J : Type} (u : TemporalAmplitude I) (v : TemporalAmplitude J) :
    TemporalAmplitude (I × J) := fun z => u z.1 * v z.2

def Ch16Product {I J : Type} (w : TemporalAmplitude (I × J)) : Prop :=
  ∃ u : TemporalAmplitude I, ∃ v : TemporalAmplitude J, w = ch16Tensor u v

theorem ch16_tensor_weight {I J : Type} [Fintype I] [Fintype J]
    (u : TemporalAmplitude I) (v : TemporalAmplitude J) :
    totalWeight (ch16Tensor u v) = totalWeight u * totalWeight v := by
  unfold totalWeight
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [bornWeight, ch16Tensor, norm_mul, mul_pow]

theorem ch16_tensor_normalized {I J : Type} [Fintype I] [Fintype J]
    (u : TemporalAmplitude I) (v : TemporalAmplitude J)
    (hu : IsNormalized u) (hv : IsNormalized v) : IsNormalized (ch16Tensor u v) := by
  change totalWeight (ch16Tensor u v) = 1
  rw [ch16_tensor_weight, show totalWeight u = 1 from hu,
    show totalWeight v = 1 from hv, one_mul]

theorem ch16_tensor_reduced {I J : Type} [Fintype J]
    (u : TemporalAmplitude I) (v : TemporalAmplitude J) (hv : IsNormalized v) :
    ch15Reduced (ch16Tensor u v) = ch2Outer u :=
  ch15_reduced_same_record u v hv

/-- 一般の有限二体系における積状態の必要条件：すべての2×2小行列式が零。 -/
theorem ch16_product_minor {I J : Type} (w : TemporalAmplitude (I × J))
    (hw : Ch16Product w) (i k : I) (j l : J) :
    w (i,j)*w (k,l) - w (i,l)*w (k,j) = 0 := by
  obtain ⟨u,v,rfl⟩ := hw
  unfold ch16Tensor
  ring

theorem ch16_product_pure_reduction {I J : Type} [Fintype I] [Fintype J]
    (u : TemporalAmplitude I) (v : TemporalAmplitude J)
    (hu : IsNormalized u) (hv : IsNormalized v) :
    ch15LinearEntropy (ch15Reduced (ch16Tensor u v)) = 0 := by
  rw [ch16_tensor_reduced u v hv]
  exact ch15_pure_entropy_zero u hu

/-- 有限個の部分系の積振幅。一般の振幅はこの積形に限定されない。 -/
def ch16ManyProduct {N I : Type} [Fintype N] (u : N → TemporalAmplitude I) :
    TemporalAmplitude (N → I) := fun z => ∏ a, u a (z a)

theorem ch16_many_product_born {N I : Type} [Fintype N]
    (u : N → TemporalAmplitude I) (z : N → I) :
    bornWeight (ch16ManyProduct u) z = ∏ a, bornWeight (u a) (z a) := by
  unfold bornWeight ch16ManyProduct
  rw [norm_prod]
  classical
  induction (Finset.univ : Finset N) using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_pow, ih]

/-! ## 16.2　保存的交換と非積状態 -/

theorem ch16_exchange_weight (u : TemporalAmplitude (Fin 2)) :
    totalWeight (ch15ExchangeJoint u) = totalWeight u := by
  unfold totalWeight
  rw [Fintype.sum_prod_type]
  exact ch5_embed_weight u

theorem ch16_exchange_input_product : Ch16Product (ch15ExchangeJoint ch5Input) := by
  obtain ⟨u,v,h⟩ := ch5_input_product
  refine ⟨u,v,?_⟩
  funext z
  exact h z.1 z.2

theorem ch16_exchange_output_entangled : ¬ Ch16Product (ch15ExchangeJoint ch5Output) := by
  intro h
  apply ch5_output_nonproduct
  obtain ⟨u,v,h⟩ := h
  refine ⟨u,v,?_⟩
  intro i j
  exact congrFun h (i,j)

theorem ch16_exchange_global_pure :
    ch15LinearEntropy (ch2Outer (ch15ExchangeJoint ch5Output)) = 0 := by
  apply ch15_pure_entropy_zero
  change totalWeight (ch15ExchangeJoint ch5Output) = 1
  rw [ch16_exchange_weight, ch5_output_weight]

theorem ch16_exchange_local_mixed :
    ch15LinearEntropy (ch15Reduced (ch15ExchangeJoint ch5Output)) = 288/625 :=
  ch15_exchange_entropy

theorem ch16_conserved_entanglement (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b p E F) ∧
    Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b p E F i) (fun _ => ch5Output) ∧
    Ch16Product (ch15ExchangeJoint ch5Input) ∧
    ¬ Ch16Product (ch15ExchangeJoint ch5Output) :=
  ⟨ch13_pair_shell_scattering b p E F, (ch5_pair_input_output_physical b p E F hE hF).2,
    ch16_exchange_input_product, ch16_exchange_output_entangled⟩

/-! ## 16.3　局所測定の非通信性
任意の有限複合密度行列を A の添字ごとの B ブロックに分ける。
B の完全な Kraus 族で非選択更新すると A の複素縮約行列は不変。
選択された結果で条件付けた状態が不変であるとは主張しない。 -/

def ch16ComplexTrace {J : Type} [Fintype J] (A : Ch2Matrix J) : ℂ := ∑ j, A j j

theorem ch16_trace_re {J : Type} [Fintype J] (A : Ch2Matrix J) :
    (ch16ComplexTrace A).re = ch2Trace A := by
  unfold ch16ComplexTrace ch2Trace
  rw [Complex.re_sum]

def ch16ImagScale {J : Type} (A : Ch2Matrix J) : Ch2Matrix J :=
  fun i j => Complex.I * A i j

theorem ch16_imag_trace {J : Type} [Fintype J] (A : Ch2Matrix J) :
    ch2Trace (ch16ImagScale A) = -(ch16ComplexTrace A).im := by
  unfold ch2Trace ch16ImagScale ch16ComplexTrace
  rw [Complex.im_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re]

theorem ch16_sandwich_imag {J : Type} [Fintype J] (K A : Ch2Matrix J) :
    ch14Sandwich K (ch16ImagScale A) = ch16ImagScale (ch14Sandwich K A) := by
  funext i j
  unfold ch14Sandwich ch16ImagScale
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem ch16_nonselective_imag {J R : Type} [Fintype J] [Fintype R]
    (K : R → Ch2Matrix J) (A : Ch2Matrix J) :
    ch14Nonselective K (ch16ImagScale A) = ch16ImagScale (ch14Nonselective K A) := by
  funext i j
  change (∑ r, ch14Sandwich (K r) (ch16ImagScale A) i j) =
    Complex.I * (∑ r, ch14Sandwich (K r) A i j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [ch16_sandwich_imag] <;> rfl

/-- 第十四章の完全性は任意行列に課されるので、iA にも適用できる。 -/
theorem ch16_real_trace_preserved {J R : Type} [Fintype J] [Fintype R]
    (K : R → Ch2Matrix J) (hK : Ch14Complete K) (A : Ch2Matrix J) :
    ch2Trace (ch14Nonselective K A) = ch2Trace A := by
  rw [ch14_nonselective_trace, ch14_mixed_probability_sum K hK]

theorem ch16_complex_trace_preserved {J R : Type} [Fintype J] [Fintype R]
    (K : R → Ch2Matrix J) (hK : Ch14Complete K) (A : Ch2Matrix J) :
    ch16ComplexTrace (ch14Nonselective K A) = ch16ComplexTrace A := by
  apply Complex.ext
  · rw [ch16_trace_re, ch16_trace_re, ch16_real_trace_preserved K hK]
  · have h := ch16_real_trace_preserved K hK (ch16ImagScale A)
    rw [ch16_nonselective_imag, ch16_imag_trace, ch16_imag_trace] at h
    linarith

def ch16Block {I J : Type} (A : Ch2Matrix (I × J)) (i j : I) : Ch2Matrix J :=
  fun k l => A (i,k) (j,l)

def ch16PartialTrace {I J : Type} [Fintype J] (A : Ch2Matrix (I × J)) : Ch2Matrix I :=
  fun i j => ch16ComplexTrace (ch16Block A i j)

def ch16LocalNonselective {I J R : Type} [Fintype J] [Fintype R]
    (K : R → Ch2Matrix J) (A : Ch2Matrix (I × J)) : Ch2Matrix (I × J) :=
  fun x y => ch14Nonselective K (ch16Block A x.1 y.1) x.2 y.2

theorem ch16_partial_outer {I J : Type} [Fintype J] (w : TemporalAmplitude (I × J)) :
    ch16PartialTrace (ch2Outer w) = ch15Reduced w := rfl

theorem ch16_no_signaling {I J R : Type} [Fintype J] [Fintype R]
    (K : R → Ch2Matrix J) (hK : Ch14Complete K) (A : Ch2Matrix (I × J)) :
    ch16PartialTrace (ch16LocalNonselective K A) = ch16PartialTrace A := by
  funext i j
  change ch16ComplexTrace (ch14Nonselective K (ch16Block A i j)) =
    ch16ComplexTrace (ch16Block A i j)
  exact ch16_complex_trace_preserved K hK _

theorem ch16_no_signaling_choice {I J R T : Type} [Fintype J] [Fintype R] [Fintype T]
    (K : R → Ch2Matrix J) (L : T → Ch2Matrix J)
    (hK : Ch14Complete K) (hL : Ch14Complete L) (A : Ch2Matrix (I × J)) :
    ch16PartialTrace (ch16LocalNonselective K A) =
      ch16PartialTrace (ch16LocalNonselective L A) := by
  rw [ch16_no_signaling K hK, ch16_no_signaling L hL]

theorem ch16_no_signaling_effect {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (K : R → Ch2Matrix J) (hK : Ch14Complete K) (A : Ch2Matrix (I × J))
    (v : TemporalAmplitude I) :
    ch8EffectWeight (ch16PartialTrace (ch16LocalNonselective K A)) v =
      ch8EffectWeight (ch16PartialTrace A) v := by
  rw [ch16_no_signaling K hK]

/-! ## 16.4　CHSH：有限局所隠れ変数の上限
各隠れ変数に4つの決定論的二値結果を割り当てる。
共通の非負規格化分布は測定設定に依存しない。 -/

def ch16CHSH (e : Fin 2 → Fin 2 → ℝ) : ℝ := e 0 0 + e 0 1 + e 1 0 - e 1 1

def Ch16Sign (a : ℝ) : Prop := a = 1 ∨ a = -1

theorem ch16_deterministic_bound (a0 a1 b0 b1 : ℝ)
    (ha0 : Ch16Sign a0) (ha1 : Ch16Sign a1) (hb0 : Ch16Sign b0) (hb1 : Ch16Sign b1) :
    |a0*b0 + a0*b1 + a1*b0 - a1*b1| ≤ 2 := by
  rcases ha0 with h | h <;> rcases ha1 with h' | h' <;>
    rcases hb0 with k | k <;> rcases hb1 with k' | k' <;>
    rw [h,h',k,k'] <;> norm_num

def ch16HiddenCorrelation {D : Type} [Fintype D] (w : D → ℝ)
    (a b : D → Fin 2 → ℝ) (x y : Fin 2) : ℝ := ∑ d, w d * a d x * b d y

theorem ch16_classical_chsh {D : Type} [Fintype D] (w : D → ℝ)
    (a b : D → Fin 2 → ℝ) (hw : ∀ d, 0 ≤ w d) (hn : (∑ d, w d) = 1)
    (ha : ∀ d x, Ch16Sign (a d x)) (hb : ∀ d y, Ch16Sign (b d y)) :
    |ch16CHSH (ch16HiddenCorrelation w a b)| ≤ 2 := by
  let c : D → ℝ := fun d => a d 0*b d 0 + a d 0*b d 1 + a d 1*b d 0 - a d 1*b d 1
  have he : ch16CHSH (ch16HiddenCorrelation w a b) = ∑ d, w d * c d := by
    unfold ch16CHSH ch16HiddenCorrelation
    simp only [c, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  rw [he]
  have hc (d : D) : |c d| ≤ 2 :=
    ch16_deterministic_bound _ _ _ _ (ha d 0) (ha d 1) (hb d 0) (hb d 1)
  apply abs_le.mpr
  constructor
  · calc
      -(2 : ℝ) = ∑ d, w d * (-2) := by rw [← Finset.sum_mul, hn, one_mul]
      _ ≤ ∑ d, w d * c d := Finset.sum_le_sum (fun d _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (hc d)).1 (hw d))
  · calc
      (∑ d, w d * c d) ≤ ∑ d, w d * 2 := Finset.sum_le_sum (fun d _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (hc d)).2 (hw d))
      _ = 2 := by rw [← Finset.sum_mul, hn, one_mul]

/-! ## 16.5　量子 CHSH の有理数による具体例
実対称 involution を複素 Hilbert 空間の二値観測量として埋め込む。
非最大もつれ状態 (3|00⟩+4|11⟩)/5。設定は Z,X と (3Z±4X)/5。
最大違反や Tsirelson 上限はここでは証明しない。 -/

abbrev Ch16RealMatrix := Fin 2 → Fin 2 → ℝ

def ch16Z : Ch16RealMatrix := fun i j => if i = j then (if i = 0 then 1 else -1) else 0

def ch16X : Ch16RealMatrix := fun i j => if i = j then 0 else 1

def ch16Alice (x : Fin 2) : Ch16RealMatrix := if x = 0 then ch16Z else ch16X

def ch16Bob (y : Fin 2) : Ch16RealMatrix := fun i j =>
  (3/5 : ℝ)*ch16Z i j + (if y = 0 then (4/5 : ℝ) else -4/5)*ch16X i j

def Ch16Dichotomic (A : Ch16RealMatrix) : Prop :=
  (∀ i j, A i j = A j i) ∧
  ∀ i j, (∑ k, A i k * A k j) = if i = j then 1 else 0

theorem ch16_alice_dichotomic (x : Fin 2) : Ch16Dichotomic (ch16Alice x) := by
  constructor <;> intro i j <;> fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [ch16Alice, ch16Z, ch16X, Fin.sum_univ_two]

theorem ch16_bob_dichotomic (y : Fin 2) : Ch16Dichotomic (ch16Bob y) := by
  constructor <;> intro i j <;> fin_cases y <;> fin_cases i <;> fin_cases j <;>
    norm_num [ch16Bob, ch16Z, ch16X, Fin.sum_univ_two]

def ch16Sign (r : Fin 2) : ℝ := if r = 0 then 1 else -1

def ch16Project (A : Ch16RealMatrix) (r : Fin 2) : Ch16RealMatrix := fun i j =>
  ((if i = j then 1 else 0) + ch16Sign r * A i j)/2

def ch16RealState (i j : Fin 2) : ℝ :=
  if i = j then (if i = 0 then 3/5 else 4/5) else 0

def ch16QuantumState : TemporalAmplitude (Fin 2 × Fin 2) :=
  fun z => (ch16RealState z.1 z.2 : ℂ)

theorem ch16_quantum_normalized : IsNormalized ch16QuantumState := by
  change totalWeight ch16QuantumState = 1
  unfold totalWeight
  rw [Fintype.sum_prod_type]
  norm_num [bornWeight, ch16QuantumState, ch16RealState, Fin.sum_univ_two, Complex.norm_real]

theorem ch16_quantum_entangled : ¬ Ch16Product ch16QuantumState := by
  intro h
  have he := ch16_product_minor ch16QuantumState h (0 : Fin 2) 1 (0 : Fin 2) 1
  norm_num [ch16QuantumState, ch16RealState] at he

def ch16Correlation (A B : Ch16RealMatrix) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
    ch16RealState i j * A i k * B j l * ch16RealState k l

def ch16TensorObservable (A B : Ch16RealMatrix) : Ch2Matrix (Fin 2 × Fin 2) :=
  fun z w => (A z.1 w.1 : ℂ) * (B z.2 w.2 : ℂ)

/-- 実数計算を複素量子状態の二次形式に接続する。 -/
theorem ch16_correlation_quantum (A B : Ch16RealMatrix) :
    (ch2Quadratic
      (ch16TensorObservable A B)
      ch16QuantumState).re =
        ch16Correlation A B := by
  unfold ch2Quadratic ch16TensorObservable
    ch16QuantumState ch16Correlation
  simp only [Fintype.sum_prod_type, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have hs : star (ch16RealState i j : ℂ) =
      (ch16RealState i j : ℂ) := by simp
  rw [hs]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re] <;> ring

def ch16QuantumCorrelation (x y : Fin 2) : ℝ := ch16Correlation (ch16Alice x) (ch16Bob y)

theorem ch16_quantum_correlations :
    ch16QuantumCorrelation 0 0 = 3/5 ∧ ch16QuantumCorrelation 0 1 = 3/5 ∧
    ch16QuantumCorrelation 1 0 = 96/125 ∧ ch16QuantumCorrelation 1 1 = -96/125 := by
  norm_num [ch16QuantumCorrelation, ch16Correlation, ch16Alice, ch16Bob,
    ch16RealState, ch16Z, ch16X, Fin.sum_univ_two]

theorem ch16_quantum_chsh : ch16CHSH ch16QuantumCorrelation = 342/125 := by
  obtain ⟨h00,h01,h10,h11⟩ := ch16_quantum_correlations
  unfold ch16CHSH
  rw [h00,h01,h10,h11]
  norm_num

theorem ch16_quantum_violation : 2 < |ch16CHSH ch16QuantumCorrelation| := by
  rw [ch16_quantum_chsh]
  norm_num

/-- 局所射影の積に対応する実二値同時結果の Born 重み。 -/
def ch16Outcome (x y r s : Fin 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (∑ k : Fin 2, ∑ l : Fin 2,
      ch16Project (ch16Alice x) r i k * ch16Project (ch16Bob y) s j l *
        ch16RealState k l)^2

/-- 実係数で計算した同時結果の重みは複素振幅への局所射影積の Born 重み。 -/
theorem ch16_outcome_born (x y r s : Fin 2) :
    ch16Outcome x y r s = totalWeight (ch5Apply
      (ch16TensorObservable
        (ch16Project (ch16Alice x) r)
        (ch16Project (ch16Bob y) s))
      ch16QuantumState) := by
  unfold ch16Outcome totalWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : ch5Apply
      (ch16TensorObservable
        (ch16Project (ch16Alice x) r)
        (ch16Project (ch16Bob y) s))
      ch16QuantumState (i,j) =
      ((∑ k : Fin 2, ∑ l : Fin 2,
        ch16Project (ch16Alice x) r i k *
        ch16Project (ch16Bob y) s j l *
        ch16RealState k l : ℝ) : ℂ) := by
    unfold ch5Apply ch16TensorObservable ch16QuantumState
    simp only [Fintype.sum_prod_type,
      Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [bornWeight, h, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

theorem ch16_outcome_nonneg (x y r s : Fin 2) : 0 ≤ ch16Outcome x y r s := by
  unfold ch16Outcome
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

set_option maxHeartbeats 1000000 in
theorem ch16_outcome_normalized (x y : Fin 2) :
    (∑ r : Fin 2, ∑ s : Fin 2, ch16Outcome x y r s) = 1 := by
  fin_cases x <;> fin_cases y <;> norm_num [ch16Outcome, ch16Project, ch16Sign,
    ch16Alice, ch16Bob, ch16RealState, ch16Z, ch16X, Fin.sum_univ_two]

set_option maxHeartbeats 1000000 in
theorem ch16_outcome_correlation (x y : Fin 2) :
    (∑ r : Fin 2, ∑ s : Fin 2, ch16Sign r * ch16Sign s * ch16Outcome x y r s) =
      ch16QuantumCorrelation x y := by
  fin_cases x <;> fin_cases y <;> norm_num [ch16Outcome, ch16Project, ch16Sign,
    ch16QuantumCorrelation, ch16Correlation, ch16Alice, ch16Bob, ch16RealState,
    ch16Z, ch16X, Fin.sum_univ_two]

/-- 具体的な Born 相関を、共通の有限局所決定論的模型で再現できない。 -/
theorem ch16_no_hidden_model {D : Type} [Fintype D] (w : D → ℝ)
    (a b : D → Fin 2 → ℝ) (hw : ∀ d, 0 ≤ w d) (hn : (∑ d, w d) = 1)
    (ha : ∀ d x, Ch16Sign (a d x)) (hb : ∀ d y, Ch16Sign (b d y)) :
    ch16HiddenCorrelation w a b ≠ ch16QuantumCorrelation := by
  intro h
  have hc := ch16_classical_chsh w a b hw hn ha hb
  rw [h] at hc
  exact (not_le_of_gt ch16_quantum_violation) hc

/-! ## 16.6　同種粒子の二体交換対称性
交換符号は選択する条件。スピンと統計の対応はここからは従わない。 -/

def ch16Swap {I : Type} (w : TemporalAmplitude (I × I)) : TemporalAmplitude (I × I) :=
  fun z => w (z.2,z.1)

def Ch16Symmetric {I : Type} (w : TemporalAmplitude (I × I)) : Prop :=
  ∀ i j, w (j,i) = w (i,j)

def Ch16Antisymmetric {I : Type} (w : TemporalAmplitude (I × I)) : Prop :=
  ∀ i j, w (j,i) = -w (i,j)

theorem ch16_swap_involution {I : Type} (w : TemporalAmplitude (I × I)) :
    ch16Swap (ch16Swap w) = w := by
  funext z
  rcases z with ⟨i,j⟩
  rfl

theorem ch16_swap_inner {I : Type} [Fintype I] :
    Ch5InnerPreserving (ch16Swap : TemporalAmplitude (I × I) → TemporalAmplitude (I × I)) := by
  intro u v
  unfold temporalInner ch16Swap
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

def ch16SymPart {I : Type} (w : TemporalAmplitude (I × I)) : TemporalAmplitude (I × I) :=
  fun z => (w z + ch16Swap w z)/2

def ch16AntiPart {I : Type} (w : TemporalAmplitude (I × I)) : TemporalAmplitude (I × I) :=
  fun z => (w z - ch16Swap w z)/2

theorem ch16_sym_part {I : Type} (w : TemporalAmplitude (I × I)) :
    Ch16Symmetric (ch16SymPart w) := by
  intro i j
  unfold ch16SymPart ch16Swap
  ring

theorem ch16_anti_part {I : Type} (w : TemporalAmplitude (I × I)) :
    Ch16Antisymmetric (ch16AntiPart w) := by
  intro i j
  unfold ch16AntiPart ch16Swap
  ring

theorem ch16_exchange_decomposition {I : Type} (w : TemporalAmplitude (I × I)) (z : I × I) :
    ch16SymPart w z + ch16AntiPart w z = w z := by
  unfold ch16SymPart ch16AntiPart
  ring

theorem ch16_sym_idempotent {I : Type} (w : TemporalAmplitude (I × I)) :
    ch16SymPart (ch16SymPart w) = ch16SymPart w := by
  funext z
  rcases z with ⟨i,j⟩
  unfold ch16SymPart ch16Swap
  ring

theorem ch16_anti_idempotent {I : Type} (w : TemporalAmplitude (I × I)) :
    ch16AntiPart (ch16AntiPart w) = ch16AntiPart w := by
  funext z
  rcases z with ⟨i,j⟩
  unfold ch16AntiPart ch16Swap
  ring

/-- 排除は完全な一粒子モード（内部・スピンなどを含むラベル）の一致に対するもの。 -/
theorem ch16_pauli_diagonal {I : Type} (w : TemporalAmplitude (I × I))
    (hw : Ch16Antisymmetric w) (i : I) : w (i,i) = 0 := by
  have h := hw i i
  linear_combination (1/2 : ℂ) * h

theorem ch16_pauli_probability {I : Type} (w : TemporalAmplitude (I × I))
    (hw : Ch16Antisymmetric w) (i : I) : bornWeight w (i,i) = 0 := by
  simp [bornWeight, ch16_pauli_diagonal w hw i]

theorem ch16_same_mode_bosonic {I : Type} (u : TemporalAmplitude I) :
    Ch16Symmetric (ch16Tensor u u) := by
  intro i j
  unfold ch16Tensor
  ring

theorem ch16_same_mode_bosonic_normalized {I : Type} [Fintype I]
    (u : TemporalAmplitude I) (hu : IsNormalized u) :
    IsNormalized (ch16Tensor u u) := ch16_tensor_normalized u u hu hu

/-- 反対称部分空間を保つには交換と可換な操作であれば十分。 -/
theorem ch16_antisymmetric_preserved {I : Type}
    (U : TemporalAmplitude (I × I) →ₗ[ℂ] TemporalAmplitude (I × I))
    (hU : ∀ w, ch16Swap (U w) = U (ch16Swap w))
    (w : TemporalAmplitude (I × I)) (hw : Ch16Antisymmetric w) :
    Ch16Antisymmetric (U w) := by
  have hs : ch16Swap w = -w := by
    funext z
    exact hw z.1 z.2
  have h := hU w
  rw [hs, map_neg] at h
  intro i j
  exact congrFun h (i,j)

theorem ch16_symmetric_preserved {I : Type}
    (U : TemporalAmplitude (I × I) → TemporalAmplitude (I × I))
    (hU : ∀ w, ch16Swap (U w) = U (ch16Swap w))
    (w : TemporalAmplitude (I × I)) (hw : Ch16Symmetric w) : Ch16Symmetric (U w) := by
  have hs : ch16Swap w = w := by
    funext z
    exact hw z.1 z.2
  have h := hU w
  rw [hs] at h
  intro i j
  exact congrFun h (i,j)

/-- 二つの異なるモードに対する規格化された反対称振幅。 -/
def ch16FermionExample : TemporalAmplitude (Fin 2 × Fin 2) :=
  fun z => if z.1 = z.2 then 0 else
    if z.1 = 0 then (ch6ClockScale (Fin 2) : ℂ) else -(ch6ClockScale (Fin 2) : ℂ)

theorem ch16_fermion_antisymmetric : Ch16Antisymmetric ch16FermionExample := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [ch16FermionExample]

theorem ch16_fermion_normalized : IsNormalized ch16FermionExample := by
  change totalWeight ch16FermionExample = 1
  unfold totalWeight
  rw [Fintype.sum_prod_type]
  norm_num [bornWeight, ch16FermionExample, Fin.sum_univ_two, Complex.norm_real, sq_abs] <;>
    nlinarith [ch6_binary_scale]

theorem ch16_boson_same_mode_example :
    IsNormalized (ch16Tensor (basisAmplitude (0 : Fin 2)) (basisAmplitude (0 : Fin 2))) ∧
    Ch16Symmetric (ch16Tensor (basisAmplitude (0 : Fin 2)) (basisAmplitude (0 : Fin 2))) ∧
    bornWeight (ch16Tensor (basisAmplitude (0 : Fin 2)) (basisAmplitude (0 : Fin 2))) (0,0) = 1 := by
  refine ⟨ch16_same_mode_bosonic_normalized _ (basisAmplitude_normalized 0),
    ch16_same_mode_bosonic _, ?_⟩
  norm_num [bornWeight, ch16Tensor, basisAmplitude]

/-! ## 16.7　未決の物理的同定と限定的統合
量子相関の観測には装置・設定の独立性・実際の空間局所性・保存則との
同時整合が必要。以下の Prop は仮定として採用せず検査仕様を定義する。 -/

def Ch16PhysicalBellGoal {S : Type} (physical : S → Prop)
    (actual : S → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∃ s, physical s ∧ ∀ x y r t, actual s x y r t = ch16Outcome x y r t

def Ch16StatisticsGoal {S I : Type} (physical : S → Prop)
    (repr : S → TemporalAmplitude (I × I)) (fermionic : Prop) : Prop :=
  (∃ s, physical s ∧ repr s ≠ 0) ∧
  ∀ s, physical s → (fermionic → Ch16Antisymmetric (repr s)) ∧
    (¬ fermionic → Ch16Symmetric (repr s))

theorem ch16_bell_certificate :
    IsNormalized ch16QuantumState ∧ ¬ Ch16Product ch16QuantumState ∧
    (∀ x, Ch16Dichotomic (ch16Alice x)) ∧ (∀ y, Ch16Dichotomic (ch16Bob y)) ∧
    (∀ x y, (∑ r : Fin 2, ∑ s : Fin 2, ch16Outcome x y r s) = 1) ∧
    ch16CHSH ch16QuantumCorrelation = 342/125 ∧ 2 < |ch16CHSH ch16QuantumCorrelation| :=
  ⟨ch16_quantum_normalized, ch16_quantum_entangled, ch16_alice_dichotomic,
    ch16_bob_dichotomic, ch16_outcome_normalized, ch16_quantum_chsh, ch16_quantum_violation⟩

theorem ch16_entanglement_certificate :
    Ch16Product (ch15ExchangeJoint ch5Input) ∧ ¬ Ch16Product (ch15ExchangeJoint ch5Output) ∧
    ch15LinearEntropy (ch2Outer (ch15ExchangeJoint ch5Output)) = 0 ∧
    ch15LinearEntropy (ch15Reduced (ch15ExchangeJoint ch5Output)) = 288/625 :=
  ⟨ch16_exchange_input_product, ch16_exchange_output_entangled,
    ch16_exchange_global_pure, ch16_exchange_local_mixed⟩

#print axioms ch16_tensor_weight
#print axioms ch16_tensor_normalized
#print axioms ch16_tensor_reduced
#print axioms ch16_product_minor
#print axioms ch16_many_product_born
#print axioms ch16_exchange_weight
#print axioms ch16_exchange_input_product
#print axioms ch16_exchange_output_entangled
#print axioms ch16_conserved_entanglement
#print axioms ch16_complex_trace_preserved
#print axioms ch16_no_signaling
#print axioms ch16_no_signaling_choice
#print axioms ch16_no_signaling_effect
#print axioms ch16_classical_chsh
#print axioms ch16_alice_dichotomic
#print axioms ch16_bob_dichotomic
#print axioms ch16_quantum_normalized
#print axioms ch16_correlation_quantum
#print axioms ch16_quantum_correlations
#print axioms ch16_quantum_chsh
#print axioms ch16_outcome_born
#print axioms ch16_outcome_nonneg
#print axioms ch16_outcome_normalized
#print axioms ch16_outcome_correlation
#print axioms ch16_no_hidden_model
#print axioms ch16_swap_inner
#print axioms ch16_exchange_decomposition
#print axioms ch16_sym_idempotent
#print axioms ch16_anti_idempotent
#print axioms ch16_pauli_diagonal
#print axioms ch16_pauli_probability
#print axioms ch16_antisymmetric_preserved
#print axioms ch16_symmetric_preserved
#print axioms ch16_fermion_antisymmetric
#print axioms ch16_fermion_normalized
#print axioms ch16_boson_same_mode_example
#print axioms ch16_bell_certificate
#print axioms ch16_entanglement_certificate

end TemporalReconstruction
