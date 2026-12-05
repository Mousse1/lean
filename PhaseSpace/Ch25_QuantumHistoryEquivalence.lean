module

public import PhaseSpace.Ch24_ConstraintsFourierCompatibility
public import PhaseSpace.Ch21b_SymmetricHistoryDirections

/-!
# 第二十五章　量子履歴の表現同値性と統計的方向性

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第24章の共役移送と第18章の有限適応実験の同値性を接続し、
第21章・補遺の反復 instrument と対称な二群の集中を移送する。

W は状態の対応であって、時空変位の対応 F ではない。
K_X,r = W K_T,r W† と具体的に構成し、分岐対応は仮定せず導く。
記録 r と終端評価（変位ラベルを含む）は共通に保つ。
出力側の固定位置基底測定は、この移送 instrument と一般には異なる。
二群は開始時に一度選択して保持する。毎回選び直す混合ではない。
保存的な装置の実装、較正、偏りの持続の原因、時計軸の創発は未決。
量子的な不確定性の根源的帰属を時間・空間の片方に限定しない。

実行：lake build +PhaseSpace.Ch25_QuantumHistoryEquivalence
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 25.1　共役移送と分岐操作の整合 -/

theorem ch25_sandwich_chain {I : Type} [Fintype I]
    (K W A : Ch2Matrix I) :
    ch14Sandwich K (ch14Sandwich W A) = ch14Sandwich (ch23Compose K W) A := by
  simp only [ch24_sandwich_compose, ch24_adjoint_compose, ch24_compose_assoc]

theorem ch25_transport_right {I : Type} [Fintype I]
    (W K : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity) :
    ch23Compose (ch24Transport W K) W = ch23Compose W K := by
  unfold ch24Transport
  rw [ch24_sandwich_compose, ch24_compose_assoc, hW, ch24_compose_identity_right]

/-- 全分岐の対応は共役移送の定義と W†W=1 から従う。 -/
theorem ch25_transport_branch {I : Type} [Fintype I] (W K A : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity) :
    ch14Sandwich (ch24Transport W K) (ch24Transport W A) =
      ch24Transport W (ch14Sandwich K A) := by
  calc
    _ = ch14Sandwich (ch23Compose (ch24Transport W K) W) A :=
      ch25_sandwich_chain (ch24Transport W K) W A
    _ = ch14Sandwich (ch23Compose W K) A := by rw [ch25_transport_right W K hW]
    _ = _ := (ch25_sandwich_chain W K A).symm

/-- 行列の共役移送は実数倍と整合する。 -/
theorem ch25_transport_scale {I : Type} [Fintype I] (W A : Ch2Matrix I) (s : ℝ) :
    ch24Transport W (ch14ScaleMatrix s A) = ch14ScaleMatrix s (ch24Transport W A) :=
  ch18_sandwich_scale W A s

def ch25MatrixEquiv {I : Type} [Fintype I] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity) : Ch2Matrix I ≃ Ch2Matrix I where
  toFun := ch24Transport W
  invFun := ch24Transport (ch23Adjoint W)
  left_inv := fun A => ch24_transport_inverse W A hW
  right_inv := by
    intro A
    have h := ch24_transport_inverse (ch23Adjoint W) A
      (by rw [ch24_adjoint_involution]; exact hV)
    rwa [ch24_adjoint_involution] at h

def ch25Step {I M R : Type} [Fintype I] (W : Ch2Matrix I)
    (K : M → R → Ch2Matrix I) : Ch18Step I M R :=
  ch18SingleStep (fun m r => ch24Transport W (K m r))

/-- 第18章の同値性の三条件をここで具体的に証明する。 -/
theorem ch25_match {I M R : Type} [Fintype I] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (K : M → R → Ch2Matrix I) :
    Ch18Match (ch25MatrixEquiv W hW hV) (ch18SingleStep K) (ch25Step W K) := by
  constructor
  · intro A
    exact ch24_transport_trace W A hW
  · intro s A
    exact ch25_transport_scale W A s
  · intro m r A
    exact ch25_transport_branch W (K m r) A hW

/-- 密度行列の許容性も移送される。 -/
theorem ch25_density {I : Type} [Fintype I] (W A : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hA : Ch18Density A) : Ch18Density (ch24Transport W A) := by
  refine ⟨ch24_transport_positive W A hA.1, ch24_transport_hermitian W A hA.2.1, ?_⟩
  rw [ch24_transport_trace W A hW, hA.2.2]

/-- 移送後の instrument は全入力で完全。有限 Kraus 作用として正性も維持する。 -/
theorem ch25_complete {I R : Type} [Fintype I] [Fintype R] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (K : R → Ch2Matrix I) (hK : Ch14Complete K) :
    Ch14Complete (fun r => ch24Transport W (K r)) := by
  intro B
  let A := ch24Transport (ch23Adjoint W) B
  have hB : ch24Transport W A = B := (ch25MatrixEquiv W hW hV).apply_symm_apply B
  rw [← hB]
  calc
    _ = ∑ r, ch2Trace (ch14Sandwich (ch24Transport W (K r)) (ch24Transport W A)) := by
      simp only [ch14_sandwich_trace]
    _ = ∑ r, ch2Trace (ch24Transport W (ch14Sandwich (K r) A)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [ch25_transport_branch W (K r) A hW]
    _ = ∑ r, ch14MixedProbability K r A := by
      apply Finset.sum_congr rfl
      intro r _
      exact ch24_transport_trace W _ hW
    _ = ch2Trace A := ch14_mixed_probability_sum K hK A
    _ = _ := (ch24_transport_trace W A hW).symm

theorem ch25_valid {I M R : Type} [Fintype I] [Fintype R] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (K : M → R → Ch2Matrix I) (hK : ∀ m, Ch14Complete (K m)) :
    Ch18Valid (ch25Step W K) :=
  ch18_single_valid _ (fun m => ch25_complete W hW hV (K m) (hK m))

/-! ## 25.2　全有限履歴・適応実験・条件付き状態 -/

theorem ch25_history {I M R : Type} [Fintype I] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (K : M → R → Ch2Matrix I) (policy : List R → M)
    (history : List R) (A : Ch2Matrix I) :
    ch18HistoryWeight (ch25Step W K) policy history (ch24Transport W A) =
      ch18HistoryWeight (ch18SingleStep K) policy history A :=
  ch18_history_match _ _ _ (ch25_match W hW hV K) policy history A

theorem ch25_conditional {I M R : Type} [Fintype I] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (K : M → R → Ch2Matrix I) (policy : List R → M)
    (history : List R) (A : Ch2Matrix I) :
    ch18Normalize (ch18Run (ch25Step W K) policy [] history (ch24Transport W A)) =
      ch24Transport W (ch18Normalize (ch18Run (ch18SingleStep K) policy [] history A)) :=
  ch18_history_normalized_match _ _ _ (ch25_match W hW hV K) policy history A

/-- 任意の有限終端評価を保つ。物理的確率として読むには完全性・正性・規格化を用いる。 -/
theorem ch25_tree {I M R : Type} [Fintype I] [Fintype R] (W : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (K : M → R → Ch2Matrix I) (policy : List R → M) (payoff : List R → ℝ)
    (N : ℕ) (past : List R) (A : Ch2Matrix I) :
    ch18TreeWeight (ch25Step W K) policy payoff N past (ch24Transport W A) =
      ch18TreeWeight (ch18SingleStep K) policy payoff N past A :=
  ch18_tree_match _ _ _ (ch25_match W hW hV K) policy payoff N past A

/-- 第23章の具体的な任意方向数の Fourier 核に適用する。 -/
theorem ch25_fourier_tree {M R : Type} [Fintype R] (d n : ℕ)
    (K : M → R → Ch2Matrix (Ch4Grid d n)) (policy : List R → M)
    (payoff : List R → ℝ) (N : ℕ) (A : Ch2Matrix (Ch4Grid d n)) :
    ch18TreeWeight (ch25Step (ch23FourierMatrix d n) K) policy payoff N []
      (ch24FourierOperator d n A) =
    ch18TreeWeight (ch18SingleStep K) policy payoff N [] A :=
  ch25_tree _ (ch23_adjoint_left d n) (ch23_adjoint_right d n) K policy payoff N [] A

/-- 保存量と分岐が可換なら、同時移送後も可換。実装の存在は別。 -/
theorem ch25_charge_commutes {I : Type} [Fintype I] (W Q K : Ch2Matrix I)
    (hW : ch23Compose (ch23Adjoint W) W = ch23Identity)
    (hV : ch23Compose W (ch23Adjoint W) = ch23Identity)
    (h : ch23Compose Q K = ch23Compose K Q) :
    ch23Compose (ch24Transport W Q) (ch24Transport W K) =
      ch23Compose (ch24Transport W K) (ch24Transport W Q) := by
  rw [← ch24_transport_compose W Q K hW hV, ← ch24_transport_compose W K Q hW hV, h]

/-! ## 25.3　二モード Fourier 比較変換と第21章の instrument -/

/-- 第23章の Hadamard 作用を行列化する。一般格子との添字同定は第23章と同じく別。 -/
def ch25HadamardMatrix : Ch2Matrix (Fin 2) :=
  fun i j => if i = 1 ∧ j = 1 then -(1 / (Real.sqrt 2 : ℂ))
    else 1 / (Real.sqrt 2 : ℂ)

theorem ch25_hadamard_apply (u : TemporalAmplitude (Fin 2)) :
    ch5Apply ch25HadamardMatrix u = ch23Hadamard u := by
  funext i
  fin_cases i <;> norm_num [ch5Apply, ch25HadamardMatrix, ch23Hadamard,
    Fin.sum_univ_two] <;> ring

theorem ch25_hadamard_adjoint : ch23Adjoint ch25HadamardMatrix = ch25HadamardMatrix := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [ch23Adjoint, ch25HadamardMatrix, star_div]

theorem ch25_hadamard_left :
    ch23Compose (ch23Adjoint ch25HadamardMatrix) ch25HadamardMatrix = ch23Identity := by
  apply ch24_apply_ext
  intro u
  rw [ch23_apply_compose, ch25_hadamard_adjoint, ch25_hadamard_apply,
    ch25_hadamard_apply, ch23_hadamard_inverse, ch23_apply_identity]

theorem ch25_hadamard_right :
    ch23Compose ch25HadamardMatrix (ch23Adjoint ch25HadamardMatrix) = ch23Identity := by
  rw [ch25_hadamard_adjoint]
  simpa only [ch25_hadamard_adjoint] using ch25_hadamard_left

def ch25ResetStep (u : TemporalAmplitude (Fin 2)) : Ch18Step (Fin 2) Unit (Fin 2) :=
  ch25Step ch25HadamardMatrix (fun _ => ch21ResetK u)

theorem ch25_reset_valid (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    Ch18Valid (ch25ResetStep u) :=
  ch25_valid _ ch25_hadamard_left ch25_hadamard_right _ (fun _ => ch21_reset_complete u hu)

/-- 方向記録 r は同じ物理的な結果ラベルとして保持する。
    H u の位置基底を直接測って新たな方向ラベルとする操作ではない。 -/
def ch25RecordedEval (u : TemporalAmplitude (Fin 2)) (a b : ℝ)
    (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ch18TreeWeight (ch25ResetStep u) (fun _ => ()) (fun h => f (ch21Accum a b h))
    N [] (ch2Outer (ch23Hadamard u))

theorem ch25_hadamard_outer (u : TemporalAmplitude (Fin 2)) :
    ch24Transport ch25HadamardMatrix (ch2Outer u) = ch2Outer (ch23Hadamard u) := by
  unfold ch24Transport
  rw [ch14_sandwich_outer, ch25_hadamard_apply]

/-- 変換後の方向 instrument の一回の結果重みは元のモード確率。
    出力の位置基底の Born 重みとは別の読出しである。 -/
theorem ch25_reset_probability
    (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (r : Fin 2) :
    ch2Trace (ch25ResetStep u () r
      (ch2Outer (ch23Hadamard u))) = bornWeight u r := by
  change ch2Trace (ch14Sandwich
    (ch24Transport ch25HadamardMatrix (ch21ResetK u r))
    (ch2Outer (ch23Hadamard u))) = _
  rw [← ch25_hadamard_outer,
    ch25_transport_branch _ _ _ ch25_hadamard_left,
    ch24_transport_trace _ _ ch25_hadamard_left,
    ch21_reset_trace u hu]
  change (u r * star (u r)).re = bornWeight u r
  rw [ch2_mul_star_self]
  simp [bornWeight, pow_two, Complex.mul_re]

theorem ch25_recorded_eq (u : TemporalAmplitude (Fin 2)) (a b : ℝ)
    (N : ℕ) (f : ℝ → ℝ) :
    ch25RecordedEval u a b N f = ch21RecordedEval u a b N f := by
  have h := ch25_tree ch25HadamardMatrix ch25_hadamard_left ch25_hadamard_right
    (fun _ : Unit => ch21ResetK u) (fun _ => ()) (fun h => f (ch21Accum a b h))
    N [] (ch2Outer u)
  rw [ch25_hadamard_outer] at h
  exact h

theorem ch25_recorded_eval (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (a b : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    ch25RecordedEval u a b N f = ch21Eval (bornWeight u 0) a b N f 0 := by
  rw [ch25_recorded_eq, ch21_recorded_eval u hu]

/-- 変位評価を共通に保った時の平均・分散。記録回数は古典時間でない。 -/
theorem ch25_recorded_moments (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (a b : ℝ) (N : ℕ) :
    ch25RecordedEval u a b N (fun y => y) = (N : ℝ)*ch21Mean (bornWeight u 0) a b ∧
    ch25RecordedEval u a b N (fun y => (y-(N : ℝ)*ch21Mean (bornWeight u 0) a b)^2) =
      (N : ℝ)*ch21Variance (bornWeight u 0) a b := by
  constructor
  · rw [ch25_recorded_eval u hu, ch21_eval_mean, zero_add]
  · rw [ch25_recorded_eval u hu]
    simpa only [zero_add] using ch21_eval_variance (bornWeight u 0) a b N 0

theorem ch25_reverse_bound (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (a b : ℝ) (N : ℕ) (hN : 0 < N) (hm : 0 < ch21Mean (bornWeight u 0) a b) :
    ch25RecordedEval u a b N (fun y => if y ≤ 0 then 1 else 0) ≤
      ch21Variance (bornWeight u 0) a b/((N : ℝ)*(ch21Mean (bornWeight u 0) a b)^2) := by
  rw [ch25_recorded_eval u hu]
  exact ch21_reverse_bound _ _ _ (ch21_born_bounds u hu).1 (ch21_born_bounds u hu).2 N hN hm

/-! ## 25.4　固定位置測定では正負の準備を識別できない -/

theorem ch25_prepared_swap (q : ℝ) : ch21Prepared (1-q) = ch9X (ch21Prepared q) := by
  funext i
  fin_cases i <;> norm_num [ch21Prepared, ch9X, sub_sub_cancel]

/-- 同じ較正 loc を固定したまま、二群の位置確率は完全に一致する。 -/
theorem ch25_groups_position_same {X : Type} (loc : Fin 2 → X) (q : ℝ) :
    Ch22PositionSame loc (ch23Hadamard (ch21Prepared (1-q)))
      (ch23Hadamard (ch21Prepared q)) := by
  rw [ch25_prepared_swap]
  exact ch23_hadamard_swap_position loc (ch21Prepared q)

/-- 位置基底における相対符号に違いが残る。 -/
theorem ch25_groups_phase (q : ℝ) :
    ch23Hadamard (ch21Prepared (1-q)) = ch9Z (ch23Hadamard (ch21Prepared q)) := by
  rw [ch25_prepared_swap, ch23_hadamard_x]

/-- 出力側の固定した X 型基底読出し：H を適用して位置添字0を読む。
    両準備で同じ操作を用いる。独立に較正された実験装置とは未同定。 -/
def ch25FixedFringeZero (v : TemporalAmplitude (Fin 2)) : ℝ :=
  bornWeight (ch23Hadamard v) 0

theorem ch25_groups_fringe (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    ch25FixedFringeZero (ch23Hadamard (ch21Prepared q)) = q ∧
    ch25FixedFringeZero (ch23Hadamard (ch21Prepared (1-q))) = 1-q := by
  unfold ch25FixedFringeZero
  rw [ch23_hadamard_inverse, ch23_hadamard_inverse]
  exact ⟨(ch21_prepared_weights q hq h1).1,
    (ch21_prepared_weights (1-q) (by linarith) (by linarith)).1⟩

theorem ch25_groups_distinguishable {X : Type} (loc : Fin 2 → X) (q : ℝ)
    (hq : 1/2 < q) (h1 : q ≤ 1) :
    Ch22PositionSame loc (ch23Hadamard (ch21Prepared (1-q)))
      (ch23Hadamard (ch21Prepared q)) ∧
    ch25FixedFringeZero (ch23Hadamard (ch21Prepared q)) >
      ch25FixedFringeZero (ch23Hadamard (ch21Prepared (1-q))) := by
  refine ⟨ch25_groups_position_same loc q, ?_⟩
  have h := ch25_groups_fringe q (by linarith) h1
  rw [h.1, h.2]
  linarith

/-! ## 25.5　対称な履歴群と集中の移送
初期の群ラベルを保持し、各群で別の再準備 instrument を用いる。
単一の縮約状態だけからこの持続的な群ラベルを復元するものではない。 -/

def ch25RecordedMix (q δ : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (ch25RecordedEval (ch21Prepared q) δ (-δ) N f +
    ch25RecordedEval (ch21Prepared (1-q)) δ (-δ) N f)/2

theorem ch25_recorded_mix_eq (q δ : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    ch25RecordedMix q δ N f = ch21bRecordedMix q δ N f := by
  simp only [ch25RecordedMix, ch21bRecordedMix, ch25_recorded_eq]

theorem ch25_group_concentration (q δ : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) :
    (ch25RecordedEval (ch21Prepared q) δ (-δ) N
      (fun y => if ε ≤ |y/(N : ℝ)-ch21Mean q δ (-δ)| then 1 else 0) ≤
        ch21Variance q δ (-δ)/((N : ℝ)*ε^2)) ∧
    (ch25RecordedEval (ch21Prepared (1-q)) δ (-δ) N
      (fun y => if ε ≤ |y/(N : ℝ)+ch21Mean q δ (-δ)| then 1 else 0) ≤
        ch21Variance q δ (-δ)/((N : ℝ)*ε^2)) := by
  simp only [ch25_recorded_eq]
  exact ch21b_recorded_group_concentration q δ hq h1 N hN ε he

/-- 主定理：同じ位置統計を持つ二群でも、固定干渉測定と履歴統計は異なり得る。
    全体は反転対称、平均零、各群の方向の近傍以外にある確率は O(1/N)。 -/
theorem ch25_symmetric_history_certificate {X : Type} (loc : Fin 2 → X)
    (q δ : ℝ) (hq : 1/2 < q) (h1 : q ≤ 1) (hd : 0 < δ)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε)
    (heSmall : ε < ch21Mean q δ (-δ)) :
    Ch22PositionSame loc (ch23Hadamard (ch21Prepared (1-q)))
      (ch23Hadamard (ch21Prepared q)) ∧
    ch25FixedFringeZero (ch23Hadamard (ch21Prepared q)) >
      ch25FixedFringeZero (ch23Hadamard (ch21Prepared (1-q))) ∧
    (0 < ch21Mean q δ (-δ)) ∧
    (∀ f : ℝ → ℝ, ch25RecordedMix q δ N (fun y => f (-y)) =
      ch25RecordedMix q δ N f) ∧
    ch25RecordedMix q δ N (fun y => y/(N : ℝ)) = 0 ∧
    ch25RecordedMix q δ N (ch21bOutside (ch21Mean q δ (-δ)) ε N) ≤
      ch21Variance q δ (-δ)/((N : ℝ)*ε^2) ∧
    (∀ x : ℝ, (|x-ch21Mean q δ (-δ)| < ε → 0 < x) ∧
      (|x+ch21Mean q δ (-δ)| < ε → x < 0)) := by
  have hp := ch25_groups_distinguishable loc q hq h1
  refine ⟨hp.1, hp.2, ?_⟩
  simp only [ch25_recorded_mix_eq]
  exact ch21b_symmetric_history_certificate q δ hq h1 hd N hN ε he heSmall

/-! ## 25.6　証明範囲と監査
有限の共役移送を実際に定義した結果であり、独立に物理的に定めた時空
変位・時計・測定 instrument の一致を導いたものではない。
一般の多 Kraus 分岐、連続極限、重力の動的計量は後続課題。
条件付き規格化は正の履歴確率でのみ物理的意味を持つ。
以下は監査命令であり実行結果ではない。
-/

#print axioms ch25_transport_branch
#print axioms ch25_match
#print axioms ch25_density
#print axioms ch25_complete
#print axioms ch25_valid
#print axioms ch25_history
#print axioms ch25_conditional
#print axioms ch25_tree
#print axioms ch25_fourier_tree
#print axioms ch25_charge_commutes
#print axioms ch25_hadamard_left
#print axioms ch25_hadamard_right
#print axioms ch25_reset_valid
#print axioms ch25_reset_probability
#print axioms ch25_recorded_eq
#print axioms ch25_recorded_moments
#print axioms ch25_reverse_bound
#print axioms ch25_groups_position_same
#print axioms ch25_groups_fringe
#print axioms ch25_group_concentration
#print axioms ch25_symmetric_history_certificate

end TemporalReconstruction
