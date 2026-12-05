module

public import PhaseSpace.Ch17_TemporalMinimality

/-!
# 第六部　必要性・同値性・再構成定理
# 第十八章　既存の量子力学との観測同値性

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
T12, A06, A09, A12, A13 のうち有限の操作的同値性を検査する。
第一〜十七章を継承。空間波動関数・物理的位置運動量・連続力学の同定を
新しい独立公理として導入しない。
* 非規格化密度行列の分岐写像を使用。零確率履歴でも定義される。
* 正性・Hermitian性・実スカラー斉次性・全分岐の trace 完全性を明示。
  一般の分岐写像についてこれらを仮定する。これだけで完全正性や線形性は
  従わない。有限 Kraus 和の構成では完全正性も先行章から保証する。
* 設定 M、結果 R は共通の型。有限の固定長実験で、設定は過去の全履歴に依存可。
  履歴 past は最新結果が先頭。停止は有限 horizon と恒等分岐で表現可能だが、
  一般の無限停止時刻・連続結果測定は扱わない。
* trace 保存・分岐写像の intertwining から、全履歴の重みと条件付き状態、
  有限適応実験の事象重みを証明する。これらの同定条件は物理的入力ではなく
  未決の検査対象。逆向きは可逆な表現対応の場合に証明する。
* 第十七章の有限再ラベルに対しては条件を実際に証明する。
  これは通常の連続空間量子力学や十二次元幾何の観測的同定ではない。
* 最後の Goal は未証明の仕様。空模型・単一状態だけの同定を避ける。

実行：lake build +PhaseSpace.Ch18_OperationalEquivalence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 18.1　非規格化分岐と条件付き状態 -/

abbrev Ch18Step (I M R : Type) := M → R → Ch2Matrix I → Ch2Matrix I

/-- 操作的再構成に使用する局所条件。一般の写像の完全正性はこの条件だけではない。 -/
structure Ch18Valid {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) : Prop where
  positive : ∀ m r A, Ch14Positive A → Ch14Positive (step m r A)
  hermitian : ∀ m r A, Ch14Hermitian A → Ch14Hermitian (step m r A)
  scale : ∀ m r s A, step m r (ch14ScaleMatrix s A) = ch14ScaleMatrix s (step m r A)
  complete : ∀ m A, (∑ r, ch2Trace (step m r A)) = ch2Trace A

def Ch18Density {I : Type} [Fintype I] (A : Ch2Matrix I) : Prop :=
  Ch14Positive A ∧ Ch14Hermitian A ∧ ch2Trace A = 1

def ch18Normalize {I : Type} [Fintype I] (A : Ch2Matrix I) : Ch2Matrix I :=
  ch14ScaleMatrix (ch2Trace A)⁻¹ A

theorem ch18_trace_nonneg {I : Type} [Fintype I] (A : Ch2Matrix I)
    (hA : Ch14Positive A) : 0 ≤ ch2Trace A := by
  unfold ch2Trace
  apply Finset.sum_nonneg
  intro i _
  have h := hA (basisAmplitude i)
  rw [ch2_quadratic_basis] at h
  exact h

theorem ch18_normalize_density {I : Type} [Fintype I] (A : Ch2Matrix I)
    (hp : Ch14Positive A) (hh : Ch14Hermitian A) (ht : 0 < ch2Trace A) :
    Ch18Density (ch18Normalize A) := by
  refine ⟨ch14_scale_positive _ (inv_nonneg.mpr ht.le) _ hp,
    ch14_scale_hermitian _ _ hh, ?_⟩
  unfold ch18Normalize
  rw [ch14_scale_trace, inv_mul_cancel₀ (ne_of_gt ht)]

theorem ch18_branch_nonneg {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (m : M) (r : R)
    (A : Ch2Matrix I) (hA : Ch14Positive A) : 0 ≤ ch2Trace (step m r A) :=
  ch18_trace_nonneg _ (hs.positive m r A hA)

theorem ch18_branch_le {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (m : M) (r : R)
    (A : Ch2Matrix I) (hA : Ch14Positive A) : ch2Trace (step m r A) ≤ ch2Trace A := by
  classical
  rw [← hs.complete m A]
  exact Finset.single_le_sum (fun t _ => ch18_branch_nonneg step hs m t A hA)
    (Finset.mem_univ r)

theorem ch18_zero_weight_branch {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (m : M) (r : R)
    (A : Ch2Matrix I) (hA : Ch14Positive A) (hz : ch2Trace A = 0) :
    ch2Trace (step m r A) = 0 := by
  have h := ch18_branch_le step hs m r A hA
  rw [hz] at h
  exact le_antisymm h (ch18_branch_nonneg step hs m r A hA)

/-- 履歴の重み = 直前履歴の重み × 規格化状態からの条件付き確率。 -/
theorem ch18_conditional_weight {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (m : M) (r : R)
    (A : Ch2Matrix I) (ht : 0 < ch2Trace A) :
    ch2Trace (step m r A) = ch2Trace A * ch2Trace (step m r (ch18Normalize A)) := by
  unfold ch18Normalize
  rw [hs.scale, ch14_scale_trace]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]

theorem ch18_conditional_density {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (m : M) (r : R)
    (A : Ch2Matrix I) (hp : Ch14Positive A) (hh : Ch14Hermitian A)
    (ht : 0 < ch2Trace (step m r A)) : Ch18Density (ch18Normalize (step m r A)) :=
  ch18_normalize_density _ (hs.positive m r A hp) (hs.hermitian m r A hh) ht

/-! ## 18.2　有限 Kraus 族による具体的な分岐写像
一つの観測結果に複数の Kraus 添字 L があってもよい。
全 Kraus 族の trace 完全性を独立に検査する。 -/

theorem ch18_sandwich_scale {I : Type} [Fintype I] (K A : Ch2Matrix I) (s : ℝ) :
    ch14Sandwich K (ch14ScaleMatrix s A) = ch14ScaleMatrix s (ch14Sandwich K A) := by
  funext i j
  unfold ch14Sandwich ch14ScaleMatrix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem ch18_nonselective_scale {I L : Type} [Fintype I] [Fintype L]
    (K : L → Ch2Matrix I) (A : Ch2Matrix I) (s : ℝ) :
    ch14Nonselective K (ch14ScaleMatrix s A) =
      ch14ScaleMatrix s (ch14Nonselective K A) := by
  funext i j
  unfold ch14Nonselective
  simp_rw [ch18_sandwich_scale]
  simp only [ch14ScaleMatrix, Finset.mul_sum]

def ch18SingleStep {I M R : Type} [Fintype I] (K : M → R → Ch2Matrix I) : Ch18Step I M R :=
  fun m r A => ch14Sandwich (K m r) A

def ch18KrausStep {I M R L : Type} [Fintype I] [Fintype L]
    (K : M → R → L → Ch2Matrix I) : Ch18Step I M R :=
  fun m r A => ch14Nonselective (K m r) A

theorem ch18_single_valid {I M R : Type} [Fintype I] [Fintype R]
    (K : M → R → Ch2Matrix I) (hK : ∀ m, Ch14Complete (K m)) :
    Ch18Valid (ch18SingleStep K) := by
  constructor
  · intro m r A hA
    exact ch14_sandwich_positive (K m r) A hA
  · intro m r A hA
    exact ch14_sandwich_hermitian (K m r) A hA
  · intro m r s A
    exact ch18_sandwich_scale (K m r) A s
  · intro m A
    exact ch14_mixed_probability_sum (K m) (hK m) A

theorem ch18_kraus_valid {I M R L : Type} [Fintype I] [Fintype R] [Fintype L]
    (K : M → R → L → Ch2Matrix I)
    (hK : ∀ m A, (∑ r, ∑ l, ch2Trace (ch14Sandwich (K m r l) A)) = ch2Trace A) :
    Ch18Valid (ch18KrausStep K) := by
  constructor
  · intro m r A hA
    exact ch14_nonselective_positive (K m r) A hA
  · intro m r A hA
    exact ch14_nonselective_hermitian (K m r) A hA
  · intro m r s A
    exact ch18_nonselective_scale (K m r) A s
  · intro m A
    unfold ch18KrausStep
    simp only [ch14_nonselective_trace, ch14MixedProbability]
    exact hK m A

/-- 任意の有限補助系を付加した Kraus 和の正性（各結果ごと）。 -/
theorem ch18_kraus_extended_positive {I J M R L : Type}
    [Fintype I] [Fintype J] [Fintype L]
    (K : M → R → L → Ch2Matrix I) (m : M) (r : R)
    (A : Ch2Matrix (I × J)) (hA : Ch14Positive A) :
    Ch14Positive (ch18KrausStep (fun m r l => ch14Lift (K m r l)) m r A) :=
  ch14_nonselective_extended_positive (K m r) A hA

theorem ch18_single_probability {I M R : Type} [Fintype I]
    (K : M → R → Ch2Matrix I) (m : M) (r : R) (A : Ch2Matrix I) :
    ch2Trace (ch18SingleStep K m r A) = ch14MixedProbability (K m) r A := rfl

theorem ch18_single_conditional {I M R : Type} [Fintype I]
    (K : M → R → Ch2Matrix I) (m : M) (r : R) (A : Ch2Matrix I) :
    ch18Normalize (ch18SingleStep K m r A) = ch14MixedConditional (K m) r A := rfl

/-! ## 18.3　有限適応実験と履歴の確率
policy h は過去の結果 h に依存。past は最新結果が先頭。
残りの結果列 history は発生順。past を逆順に保持することで帰納法を簡潔にする。
-/

def ch18Run {I M R : Type} (step : Ch18Step I M R) (policy : List R → M) :
    List R → List R → Ch2Matrix I → Ch2Matrix I
  | _, [], A => A
  | past, r::rs, A => ch18Run step policy (r::past) rs (step (policy past) r A)

def ch18HistoryWeight {I M R : Type} [Fintype I]
    (step : Ch18Step I M R) (policy : List R → M)
    (history : List R) (A : Ch2Matrix I) : ℝ := ch2Trace (ch18Run step policy [] history A)

theorem ch18_run_positive {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (past history : List R) (A : Ch2Matrix I) (hA : Ch14Positive A) :
    Ch14Positive (ch18Run step policy past history A) := by
  induction history generalizing past A with
  | nil => simpa only [ch18Run] using hA
  | cons r rs ih =>
    simp only [ch18Run]
    exact ih (r::past) (step (policy past) r A) (hs.positive _ _ _ hA)

theorem ch18_run_hermitian {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (past history : List R) (A : Ch2Matrix I) (hA : Ch14Hermitian A) :
    Ch14Hermitian (ch18Run step policy past history A) := by
  induction history generalizing past A with
  | nil => simpa only [ch18Run] using hA
  | cons r rs ih =>
    simp only [ch18Run]
    exact ih (r::past) (step (policy past) r A) (hs.hermitian _ _ _ hA)

theorem ch18_run_weight_le {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (past history : List R) (A : Ch2Matrix I) (hA : Ch14Positive A) :
    ch2Trace (ch18Run step policy past history A) ≤ ch2Trace A := by
  induction history generalizing past A with
  | nil => simp only [ch18Run, le_refl]
  | cons r rs ih =>
    simp only [ch18Run]
    exact (ih (r::past) (step (policy past) r A) (hs.positive _ _ _ hA)).trans
      (ch18_branch_le step hs (policy past) r A hA)

theorem ch18_history_bounds {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (history : List R) (A : Ch2Matrix I) (hA : Ch18Density A) :
    0 ≤ ch18HistoryWeight step policy history A ∧ ch18HistoryWeight step policy history A ≤ 1 := by
  unfold ch18HistoryWeight
  refine ⟨ch18_trace_nonneg _ (ch18_run_positive step hs policy [] history A hA.1), ?_⟩
  rw [← hA.2.2]
  exact ch18_run_weight_le step hs policy [] history A hA.1

theorem ch18_history_conditional {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (history : List R) (A : Ch2Matrix I) (hA : Ch18Density A)
    (ht : 0 < ch18HistoryWeight step policy history A) :
    Ch18Density (ch18Normalize (ch18Run step policy [] history A)) :=
  ch18_normalize_density _ (ch18_run_positive step hs policy [] history A hA.1)
    (ch18_run_hermitian step hs policy [] history A hA.2.1) ht

/-- horizon 段の全結果木を走査する。payoff は終端履歴への実数の重み。
    事象なら 0/1 の指示関数。全結果を数えるなら常に1。
    終端までの設定は policy が履歴から選ぶ。 -/
def ch18TreeWeight {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (policy : List R → M) (payoff : List R → ℝ) :
    ℕ → List R → Ch2Matrix I → ℝ
  | 0, past, A => payoff past * ch2Trace A
  | n+1, past, A => ∑ r, ch18TreeWeight step policy payoff n (r::past) (step (policy past) r A)

theorem ch18_tree_total {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (n : ℕ) (past : List R) (A : Ch2Matrix I) :
    ch18TreeWeight step policy (fun _ => 1) n past A = ch2Trace A := by
  induction n generalizing past A with
  | zero => simp [ch18TreeWeight]
  | succ n ih =>
    simp only [ch18TreeWeight]
    calc
      _ = ∑ r, ch2Trace (step (policy past) r A) := by
        apply Finset.sum_congr rfl
        intro r _
        exact ih (r::past) (step (policy past) r A)
      _ = _ := hs.complete _ _

theorem ch18_tree_bounds {I M R : Type} [Fintype I] [Fintype R]
    (step : Ch18Step I M R) (hs : Ch18Valid step) (policy : List R → M)
    (payoff : List R → ℝ) (hf : ∀ h, 0 ≤ payoff h ∧ payoff h ≤ 1)
    (n : ℕ) (past : List R) (A : Ch2Matrix I) (hA : Ch14Positive A) :
    0 ≤ ch18TreeWeight step policy payoff n past A ∧
      ch18TreeWeight step policy payoff n past A ≤ ch2Trace A := by
  induction n generalizing past A with
  | zero =>
    change 0 ≤ payoff past * ch2Trace A ∧
      payoff past * ch2Trace A ≤ ch2Trace A
    have ht : 0 ≤ ch2Trace A := ch18_trace_nonneg A hA
    constructor
    · exact mul_nonneg (hf past).1 ht
    · calc
        payoff past * ch2Trace A ≤ 1 * ch2Trace A :=
          mul_le_mul_of_nonneg_right (hf past).2 ht
        _ = ch2Trace A := one_mul _
  | succ n ih =>
    simp only [ch18TreeWeight]
    constructor
    · apply Finset.sum_nonneg
      intro r _
      exact (ih (r::past) _ (hs.positive _ _ _ hA)).1
    · rw [← hs.complete (policy past) A]
      apply Finset.sum_le_sum
      intro r _
      exact (ih (r::past) _ (hs.positive _ _ _ hA)).2

/-! ## 18.4　操作的同値性：全分岐の intertwining から有限実験全体へ
物理的に独立な二模型にこの対応が存在することは別途検証が必要。
-/

structure Ch18Match {I J M R : Type} [Fintype I] [Fintype J]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R) : Prop where
  trace_eq : ∀ A, ch2Trace (F A) = ch2Trace A
  scale_eq : ∀ s A, F (ch14ScaleMatrix s A) = ch14ScaleMatrix s (F A)
  step_eq : ∀ m r A, right m r (F A) = F (left m r A)

theorem ch18_match_symm {I J M R : Type} [Fintype I] [Fintype J]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) : Ch18Match F.symm right left := by
  constructor
  · intro B
    have ht := h.trace_eq (F.symm B)
    rw [Equiv.apply_symm_apply] at ht
    exact ht.symm
  · intro s B
    apply F.injective
    rw [Equiv.apply_symm_apply, h.scale_eq, Equiv.apply_symm_apply]
  · intro m r B
    apply F.injective
    rw [Equiv.apply_symm_apply, ← h.step_eq, Equiv.apply_symm_apply]

theorem ch18_run_match {I J M R : Type} [Fintype I] [Fintype J]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) (policy : List R → M) (past history : List R)
    (A : Ch2Matrix I) :
    ch18Run right policy past history (F A) = F (ch18Run left policy past history A) := by
  induction history generalizing past A with
  | nil => simp only [ch18Run]
  | cons r rs ih =>
    simp only [ch18Run]
    rw [h.step_eq]
    exact ih (r::past) (left (policy past) r A)

theorem ch18_history_match {I J M R : Type} [Fintype I] [Fintype J]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) (policy : List R → M) (history : List R) (A : Ch2Matrix I) :
    ch18HistoryWeight right policy history (F A) = ch18HistoryWeight left policy history A := by
  unfold ch18HistoryWeight
  rw [ch18_run_match F left right h, h.trace_eq]

theorem ch18_normalize_match {I J M R : Type} [Fintype I] [Fintype J]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) (A : Ch2Matrix I) :
    ch18Normalize (F A) = F (ch18Normalize A) := by
  unfold ch18Normalize
  rw [h.trace_eq, h.scale_eq]

theorem ch18_history_normalized_match {I J M R : Type} [Fintype I] [Fintype J]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) (policy : List R → M) (history : List R) (A : Ch2Matrix I) :
    ch18Normalize (ch18Run right policy [] history (F A)) =
      F (ch18Normalize (ch18Run left policy [] history A)) := by
  rw [ch18_run_match F left right h]
  exact ch18_normalize_match F left right h _

/-- 全ての有限 horizon、適応 policy、事象/終端重みについて一致。 -/
theorem ch18_tree_match {I J M R : Type} [Fintype I] [Fintype J] [Fintype R]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) (policy : List R → M) (payoff : List R → ℝ)
    (n : ℕ) (past : List R) (A : Ch2Matrix I) :
    ch18TreeWeight right policy payoff n past (F A) =
      ch18TreeWeight left policy payoff n past A := by
  induction n generalizing past A with
  | zero => simp only [ch18TreeWeight, h.trace_eq]
  | succ n ih =>
    simp only [ch18TreeWeight]
    apply Finset.sum_congr rfl
    intro r _
    rw [h.step_eq]
    exact ih (r::past) (left (policy past) r A)

/-- 同じ対応から逆方向の有限実験同値性も従う。 -/
theorem ch18_tree_match_reverse {I J M R : Type} [Fintype I] [Fintype J] [Fintype R]
    (F : Ch2Matrix I ≃ Ch2Matrix J) (left : Ch18Step I M R) (right : Ch18Step J M R)
    (h : Ch18Match F left right) (policy : List R → M) (payoff : List R → ℝ)
    (n : ℕ) (past : List R) (B : Ch2Matrix J) :
    ch18TreeWeight left policy payoff n past (F.symm B) =
      ch18TreeWeight right policy payoff n past B :=
  ch18_tree_match F.symm right left (ch18_match_symm F left right h) policy payoff n past B

/-! ## 18.5　有限再ラベル模型の具体的同値性
第十七章の結果を利用。格子の幾何学的意味・局所性の同定は含まない。 -/

def ch18MatrixEquiv {I J : Type} (e : I ≃ J) : Ch2Matrix I ≃ Ch2Matrix J where
  toFun := ch17Matrix e
  invFun := ch17Matrix e.symm
  left_inv := ch17_matrix_inverse e
  right_inv := by
    intro B
    funext j k
    simp [ch17Matrix]

theorem ch18_relabel_density {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) (hA : Ch18Density A) :
    Ch18Density (ch17Matrix e A) := by
  refine ⟨ch17_relabel_positive e A hA.1, ch17_relabel_hermitian e A hA.2.1, ?_⟩
  rw [ch17_relabel_trace, hA.2.2]

theorem ch18_relabel_density_iff {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Ch2Matrix I) : Ch18Density (ch17Matrix e A) ↔ Ch18Density A := by
  constructor
  · intro h
    have he := ch18_relabel_density e.symm (ch17Matrix e A) h
    rw [ch17_matrix_inverse] at he
    exact he
  · exact ch18_relabel_density e A

theorem ch18_relabel_density_surj {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (B : Ch2Matrix J) (hB : Ch18Density B) :
    ∃ A : Ch2Matrix I, Ch18Density A ∧ ch17Matrix e A = B := by
  refine ⟨ch17Matrix e.symm B, ch18_relabel_density e.symm B hB, ?_⟩
  exact (ch18MatrixEquiv e).apply_symm_apply B

theorem ch18_relabel_single_match {I J M R : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (K : M → R → Ch2Matrix I) :
    Ch18Match (ch18MatrixEquiv e) (ch18SingleStep K)
      (ch18SingleStep (fun m r => ch17Matrix e (K m r))) := by
  constructor
  · exact ch17_relabel_trace e
  · intro s A
    rfl
  · intro m r A
    exact ch17_relabel_sandwich e (K m r) A

theorem ch18_relabel_kraus_match {I J M R L : Type} [Fintype I] [Fintype J] [Fintype L]
    (e : I ≃ J) (K : M → R → L → Ch2Matrix I) :
    Ch18Match (ch18MatrixEquiv e) (ch18KrausStep K)
      (ch18KrausStep (fun m r l => ch17Matrix e (K m r l))) := by
  constructor
  · exact ch17_relabel_trace e
  · intro s A
    rfl
  · intro m r A
    exact ch17_relabel_nonselective e (K m r) A

theorem ch18_relabel_single_valid {I J M R : Type} [Fintype I] [Fintype J] [Fintype R]
    (e : I ≃ J) (K : M → R → Ch2Matrix I) (hK : ∀ m, Ch14Complete (K m)) :
    Ch18Valid (ch18SingleStep (fun m r => ch17Matrix e (K m r))) :=
  ch18_single_valid _ (fun m => ch17_relabel_complete e (K m) (hK m))

/-- 完全な有限測定族の任意の適応実験は単一内部ラベルへも移送できる。 -/
theorem ch18_flat_tree {M R : Type} [Fintype R] (n : ℕ)
    (K : M → R → Ch2Matrix (Ch4Grid 3 n)) (policy : List R → M)
    (payoff : List R → ℝ) (horizon : ℕ) (A : Ch2Matrix (Ch4Grid 3 n)) :
    ch18TreeWeight (ch18SingleStep (fun m r => ch17Matrix (ch17FlatGrid n) (K m r)))
      policy payoff horizon [] (ch17Matrix (ch17FlatGrid n) A) =
      ch18TreeWeight (ch18SingleStep K) policy payoff horizon [] A :=
  ch18_tree_match _ _ _ (ch18_relabel_single_match (ch17FlatGrid n) K) policy payoff horizon [] A

/-! ## 18.6　具体的な測定選択と古典時計による位相発展
モード/干渉の二種類の測定は第十四章の構成。操作ラベルを共有する。
-/

def ch18BinaryK (m r : Fin 2) : Ch2Matrix (Fin 2) :=
  if m = 0 then ch14ModeK r else ch14FringeK r

theorem ch18_binary_complete (m : Fin 2) :
    Ch14Complete (ch18BinaryK m) := by
  fin_cases m
  · change Ch14Complete (ch18BinaryK (0 : Fin 2))
    have h :
        ch18BinaryK (0 : Fin 2) = ch14ModeK := by
      funext r
      simp [ch18BinaryK]
    rw [h]
    exact ch14_mode_mixed_complete
  · change Ch14Complete (ch18BinaryK (1 : Fin 2))
    have h :
        ch18BinaryK (1 : Fin 2) = ch14FringeK := by
      funext r
      simp [ch18BinaryK]
    rw [h]
    exact ch14_fringe_mixed_complete

theorem ch18_binary_valid : Ch18Valid (ch18SingleStep ch18BinaryK) :=
  ch18_single_valid ch18BinaryK ch18_binary_complete

/-- 初回は干渉測定。直前結果0ならモード測定、結果1なら干渉測定。
    全履歴を利用できる一般 policy の具体例。 -/
def ch18AdaptiveBinary : List (Fin 2) → Fin 2
  | [] => 1
  | r::_ => r

theorem ch18_adaptive_binary_total (n : ℕ) (A : Ch2Matrix (Fin 2))
    (hA : Ch18Density A) :
    ch18TreeWeight (ch18SingleStep ch18BinaryK) ch18AdaptiveBinary (fun _ => 1) n [] A = 1 := by
  rw [ch18_tree_total _ ch18_binary_valid, hA.2.2]

/-- 全体系ではなく時計で条件付けた有限自由発展の密度行列が一致する。
    第六章の補完スペクトルと時計読みの条件を継承する。 -/
theorem ch18_relational_initial_state {I : Type} [Fintype I] (b : ModelParameters)
    (e k : I → ℝ) (Q τ : ℝ) (hc : Ch6Complementary e k Q) (u : TemporalAmplitude I) :
    ch2Outer (ch6Conditional b k τ u) = ch2Outer (ch6SystemAmplitude b e τ u) :=
  ch6_conditional_density b e k Q τ hc u

/-- 自由発展の後に任意の有限適応実験を行う。時計条件付き状態を初期状態に使う。 -/
theorem ch18_relational_tree {I M R : Type} [Fintype I] [Fintype R] (b : ModelParameters)
    (e k : I → ℝ) (Q τ : ℝ) (hc : Ch6Complementary e k Q) (u : TemporalAmplitude I)
    (step : Ch18Step I M R) (policy : List R → M) (payoff : List R → ℝ) (n : ℕ) :
    ch18TreeWeight step policy payoff n [] (ch2Outer (ch6Conditional b k τ u)) =
      ch18TreeWeight step policy payoff n [] (ch2Outer (ch6SystemAmplitude b e τ u)) := by
  rw [ch18_relational_initial_state b e k Q τ hc u]

/-- 自由発展・測定設定・過去結果に応じた操作を一つのラベル族にまとめる例。
    この行列を後続の設定集合に追加し、任意の相互作用・測定分岐と組み合わせる。
    自由発展の位相は先行章から継承し、各操作の物理同定は別問題。 -/
def ch18FreeMatrix {I : Type} (b : ModelParameters) (e : I → ℝ) (τ : ℝ) : Ch2Matrix I := by
  classical
  exact fun i j => if i = j then phase (τ*(-e i/b.hbar)) else 0

theorem ch18_free_apply {I : Type} [Fintype I] (b : ModelParameters)
    (e : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch5Apply (ch18FreeMatrix b e τ) u = ch6SystemAmplitude b e τ u := by
  classical
  funext i
  unfold ch5Apply ch18FreeMatrix ch6SystemAmplitude
  calc
    _ = ∑ j : I, (if j = i then u i * phase (τ*(-e i/b.hbar)) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [mul_comm]
      · simp [h, Ne.symm h]
    _ = _ := by simp

theorem ch18_free_outer {I : Type} [Fintype I] (b : ModelParameters)
    (e : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch14Sandwich (ch18FreeMatrix b e τ) (ch2Outer u) =
      ch2Outer (ch6SystemAmplitude b e τ u) := by
  rw [ch14_sandwich_outer, ch18_free_apply]

/-- 自由行列の密度行列作用を成分で計算する。混合状態にも適用。 -/
theorem ch18_free_sandwich_entry {I : Type} [Fintype I] (b : ModelParameters)
    (e : I → ℝ) (τ : ℝ) (A : Ch2Matrix I) (i j : I) :
    ch14Sandwich (ch18FreeMatrix b e τ) A i j =
      phase (τ*(-e i/b.hbar)) * A i j * star (phase (τ*(-e j/b.hbar))) := by
  classical
  unfold ch14Sandwich
  calc
    _ = ∑ k : I, (if k = i then phase (τ*(-e i/b.hbar)) * A i j *
        star (phase (τ*(-e j/b.hbar))) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        rw [if_pos (rfl : i = i)]
        calc
          _ = ∑ l : I, (if l = j then phase (τ*(-e i/b.hbar)) * A i j *
              star (phase (τ*(-e j/b.hbar))) else 0) := by
            apply Finset.sum_congr rfl
            intro l _
            by_cases hl : l = j
            · subst l
              simp [ch18FreeMatrix]
            · simp [ch18FreeMatrix, hl, Ne.symm hl]
          _ = _ := by simp
      · simp [ch18FreeMatrix, hk, Ne.symm hk]
    _ = _ := by simp

theorem ch18_free_trace {I : Type} [Fintype I] (b : ModelParameters)
    (e : I → ℝ) (τ : ℝ) (A : Ch2Matrix I) :
    ch2Trace (ch14Sandwich (ch18FreeMatrix b e τ) A) = ch2Trace A := by
  unfold ch2Trace
  apply Finset.sum_congr rfl
  intro i _
  rw [ch18_free_sandwich_entry]
  let g := phase (τ*(-e i/b.hbar))
  have hg : g * star g = 1 := by
    rw [ch2_mul_star_self, show ‖g‖ = 1 from phase_norm _]
    norm_num
  have he : g * A i i * star g = A i i := by
    calc
      _ = (g * star g) * A i i := by ring
      _ = _ := by rw [hg, one_mul]
  exact congrArg Complex.re he

/-- 自由発展、相互作用、測定を共通の設定集合に含める。
    自由発展には既知の一結果 r0 を割り当てる。他の結果は零分岐。
    M 側の K は相互作用も測定も含む任意の完全な行列族。 -/
def ch18CombinedK {I M R : Type} [DecidableEq R] (b : ModelParameters)
    (e : I → ℝ) (r0 : R) (K : M → R → Ch2Matrix I) : (ℝ ⊕ M) → R → Ch2Matrix I
  | Sum.inl τ, r => if r = r0 then ch18FreeMatrix b e τ else 0
  | Sum.inr m, r => K m r

theorem ch18_zero_sandwich {I : Type} [Fintype I] (A : Ch2Matrix I) :
    ch14Sandwich (0 : Ch2Matrix I) A = 0 := by
  funext i j
  change (∑ k : I, ∑ l : I, (0 : ℂ) * A k l * star 0) = 0
  simp

theorem ch18_combined_complete {I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (b : ModelParameters) (e : I → ℝ) (r0 : R) (K : M → R → Ch2Matrix I)
    (hK : ∀ m, Ch14Complete (K m)) (m : ℝ ⊕ M) : Ch14Complete (ch18CombinedK b e r0 K m) := by
  cases m with
  | inr m => exact hK m
  | inl τ =>
    intro A
    have h : (∑ r, ch2Trace (ch14Sandwich (ch18CombinedK b e r0 K (Sum.inl τ) r) A)) =
        ch2Trace A := by
      calc
        _ = ∑ r : R, (if r = r0 then ch2Trace A else 0) := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : r = r0
          · simp [ch18CombinedK, hr, ch18_free_trace]
          · simp [ch18CombinedK, hr, ch18_zero_sandwich, ch2Trace]
        _ = _ := by simp
    simp_rw [ch14_sandwich_trace] at h
    exact h

theorem ch18_combined_valid {I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (b : ModelParameters) (e : I → ℝ) (r0 : R) (K : M → R → Ch2Matrix I)
    (hK : ∀ m, Ch14Complete (K m)) : Ch18Valid (ch18SingleStep (ch18CombinedK b e r0 K)) :=
  ch18_single_valid _ (ch18_combined_complete b e r0 K hK)

/-! ## 18.7　物理同定の未決仕様と限定的統合
以下の Prop は定義だけであり、成立は証明しない。
物理的操作の同定では全履歴について許容状態を維持し、正確な trace と
非規格化分岐を同定する必要がある。単に波動方程式が似ているだけでは足りない。
-/

def Ch18PhysicalGoal {S I M R : Type} [Fintype I] [Fintype R]
    (physical : S → Prop) (repr : S → Ch2Matrix I) (target : Ch2Matrix I → Prop)
    (actual : M → R → S → S) (weight : S → ℝ) (step : Ch18Step I M R) : Prop :=
  Ch18Valid step ∧ (∀ s, physical s → target (repr s) ∧ Ch14Positive (repr s) ∧
    Ch14Hermitian (repr s) ∧ weight s = ch2Trace (repr s)) ∧
  (∀ A, target A → ∃ s, physical s ∧ repr s = A) ∧
  (∃ A B, target A ∧ target B ∧ Ch18Density A ∧ Ch18Density B ∧ A ≠ B) ∧
  ∀ m r s, physical s → physical (actual m r s) ∧ repr (actual m r s) = step m r (repr s)

/-- 物理的な非規格化分岐の一致から履歴全体を証明する。表現は単射でなくてよい。 -/
def ch18PhysicalRun {S M R : Type} (actual : M → R → S → S) (policy : List R → M) :
    List R → List R → S → S
  | _, [], s => s
  | past, r::rs, s => ch18PhysicalRun actual policy (r::past) rs (actual (policy past) r s)

theorem ch18_physical_run {S I M R : Type} [Fintype I] [Fintype R]
    (physical : S → Prop) (repr : S → Ch2Matrix I) (target : Ch2Matrix I → Prop)
    (actual : M → R → S → S) (weight : S → ℝ) (step : Ch18Step I M R)
    (h : Ch18PhysicalGoal physical repr target actual weight step) (policy : List R → M)
    (past history : List R) (s : S) (hs : physical s) :
    physical (ch18PhysicalRun actual policy past history s) ∧
      repr (ch18PhysicalRun actual policy past history s) =
        ch18Run step policy past history (repr s) := by
  induction history generalizing past s with
  | nil => simpa only [ch18PhysicalRun, ch18Run] using (And.intro hs (rfl : repr s = repr s))
  | cons r rs ih =>
    simp only [ch18PhysicalRun, ch18Run]
    have ha := h.2.2.2.2 (policy past) r s hs
    have he := ih (r::past) (actual (policy past) r s) ha.1
    refine ⟨he.1, ?_⟩
    rw [he.2, ha.2]

theorem ch18_physical_history_weight {S I M R : Type} [Fintype I] [Fintype R]
    (physical : S → Prop) (repr : S → Ch2Matrix I) (target : Ch2Matrix I → Prop)
    (actual : M → R → S → S) (weight : S → ℝ) (step : Ch18Step I M R)
    (h : Ch18PhysicalGoal physical repr target actual weight step) (policy : List R → M)
    (history : List R) (s : S) (hs : physical s) :
    weight (ch18PhysicalRun actual policy [] history s) = ch18HistoryWeight step policy history (repr s) := by
  have he := ch18_physical_run physical repr target actual weight step h policy [] history s hs
  have hw := (h.2.1 _ he.1).2.2.2
  calc
    _ = ch2Trace (repr (ch18PhysicalRun actual policy [] history s)) := hw
    _ = _ := congrArg ch2Trace he.2

/-- 実際の操作結果の重みを合計して有限適応実験の事象重みを構成。 -/
def ch18PhysicalTreeWeight {S M R : Type} [Fintype R]
    (actual : M → R → S → S) (weight : S → ℝ) (policy : List R → M)
    (payoff : List R → ℝ) : ℕ → List R → S → ℝ
  | 0, past, s => payoff past * weight s
  | n+1, past, s => ∑ r, ch18PhysicalTreeWeight actual weight policy payoff n
      (r::past) (actual (policy past) r s)

theorem ch18_physical_tree {S I M R : Type} [Fintype I] [Fintype R]
    (physical : S → Prop) (repr : S → Ch2Matrix I) (target : Ch2Matrix I → Prop)
    (actual : M → R → S → S) (weight : S → ℝ) (step : Ch18Step I M R)
    (h : Ch18PhysicalGoal physical repr target actual weight step) (policy : List R → M)
    (payoff : List R → ℝ) (n : ℕ) (past : List R) (s : S) (hs : physical s) :
    ch18PhysicalTreeWeight actual weight policy payoff n past s =
      ch18TreeWeight step policy payoff n past (repr s) := by
  induction n generalizing past s with
  | zero =>
    simp only [ch18PhysicalTreeWeight, ch18TreeWeight, (h.2.1 s hs).2.2.2]
  | succ n ih =>
    simp only [ch18PhysicalTreeWeight, ch18TreeWeight]
    apply Finset.sum_congr rfl
    intro r _
    have ha := h.2.2.2.2 (policy past) r s hs
    rw [ih (r::past) (actual (policy past) r s) ha.1, ha.2]

/-- 別途較正された観測ラベルを同一物理模型で扱うことが必要。
    位置・運動量・時計の識別を任意の再ラベルと混同しない。 -/
def Ch18CalibrationGoal {S X P : Type} (physical : S → Prop)
    (actualX compareX : S → X → ℝ) (actualP compareP : S → P → ℝ)
    (actualClock compareClock : S → ℝ) : Prop :=
  (∃ s t, physical s ∧ physical t ∧ actualX s ≠ actualX t) ∧
  (∃ s t, physical s ∧ physical t ∧ actualP s ≠ actualP t) ∧
  (∃ s t, physical s ∧ physical t ∧ actualClock s ≠ actualClock t) ∧
  ∀ s, physical s → actualX s = compareX s ∧ actualP s = compareP s ∧
    actualClock s = compareClock s

/-- 有限再ラベルの場合、両方の完全な測定・状態対応・全適応実験一致を同時に保証。 -/
theorem ch18_operational_certificate {I J M R : Type} [Fintype I] [Fintype J] [Fintype R]
    (e : I ≃ J) (K : M → R → Ch2Matrix I) (hK : ∀ m, Ch14Complete (K m)) :
    Ch18Valid (ch18SingleStep K) ∧
    Ch18Valid (ch18SingleStep (fun m r => ch17Matrix e (K m r))) ∧
    (∀ A, Ch18Density (ch17Matrix e A) ↔ Ch18Density A) ∧
    (∀ B, Ch18Density B → ∃ A, Ch18Density A ∧ ch17Matrix e A = B) ∧
    (∀ policy payoff n A,
      ch18TreeWeight (ch18SingleStep (fun m r => ch17Matrix e (K m r))) policy payoff n []
        (ch17Matrix e A) = ch18TreeWeight (ch18SingleStep K) policy payoff n [] A) := by
  refine ⟨ch18_single_valid K hK, ch18_relabel_single_valid e K hK,
    ch18_relabel_density_iff e, ch18_relabel_density_surj e, ?_⟩
  intro policy payoff n A
  exact ch18_tree_match _ _ _ (ch18_relabel_single_match e K) policy payoff n [] A

/-! ## 公理依存監査（コンパイル後に確認） -/
#print axioms ch18_trace_nonneg
#print axioms ch18_normalize_density
#print axioms ch18_branch_le
#print axioms ch18_zero_weight_branch
#print axioms ch18_conditional_weight
#print axioms ch18_conditional_density
#print axioms ch18_sandwich_scale
#print axioms ch18_nonselective_scale
#print axioms ch18_single_valid
#print axioms ch18_kraus_valid
#print axioms ch18_kraus_extended_positive
#print axioms ch18_single_conditional
#print axioms ch18_run_positive
#print axioms ch18_run_hermitian
#print axioms ch18_run_weight_le
#print axioms ch18_history_bounds
#print axioms ch18_history_conditional
#print axioms ch18_tree_total
#print axioms ch18_tree_bounds
#print axioms ch18_match_symm
#print axioms ch18_run_match
#print axioms ch18_history_match
#print axioms ch18_history_normalized_match
#print axioms ch18_tree_match
#print axioms ch18_tree_match_reverse
#print axioms ch18_relabel_density_iff
#print axioms ch18_relabel_density_surj
#print axioms ch18_relabel_single_match
#print axioms ch18_relabel_kraus_match
#print axioms ch18_relabel_single_valid
#print axioms ch18_flat_tree
#print axioms ch18_binary_valid
#print axioms ch18_adaptive_binary_total
#print axioms ch18_relational_tree
#print axioms ch18_free_apply
#print axioms ch18_free_outer
#print axioms ch18_free_sandwich_entry
#print axioms ch18_free_trace
#print axioms ch18_combined_valid
#print axioms ch18_physical_run
#print axioms ch18_physical_history_weight
#print axioms ch18_physical_tree
#print axioms ch18_operational_certificate

end TemporalReconstruction
