module

public import PhaseSpace.Ch21_StatisticalTimeDirection

/-!
# 第21章補遺　対称な二群と履歴ごとの統計的方向

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
既存の第21章を変更せず、ch21_tail_bound と ch21_recorded_eval を利用する。

入力：履歴の最初に群を一度だけ等確率で選ぶ。
正群では毎回 +δ を確率 q、負群では毎回 +δ を確率 1-q で記録する。
各群内部は第21章の独立反復 instrument。群を毎回選び直すのではない。

結論：全履歴の分布は反転対称、平均は零。それでも q>1/2, δ>0 なら、
各群の一歩あたりの累積変位はそれぞれ +m, -m (m=δ(2q-1)) に集中する。
両近傍の外にある履歴の確率は v/(N ε²) 以下。

ここでの「方向」はあらかじめ指定した軸に関する符号であり、
三次元の軸の選択、偏りを維持する力学、実際の時計の同定、
熱力学的時間の矢を導出したものではない。
有限 N での確率上限であり、個々の変位の単調性を保証しない。

実行：lake build +PhaseSpace.Ch21b_SymmetricHistoryDirections
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 21b.1　履歴全体に共通する群ラベルの等確率混合 -/

/-- 累積変位に対する終端評価。二群を履歴の開始時点で半々に混ぜる。 -/
def ch21bMix (q δ : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (ch21Eval q δ (-δ) N f 0 + ch21Eval (1-q) δ (-δ) N f 0)/2

/-- 正群・負群の平均は符号だけが異なる。 -/
theorem ch21b_mean_complement (q δ : ℝ) :
    ch21Mean (1-q) δ (-δ) = -ch21Mean q δ (-δ) := by
  unfold ch21Mean
  ring

theorem ch21b_variance_complement (q δ : ℝ) :
    ch21Variance (1-q) δ (-δ) = ch21Variance q δ (-δ) := by
  unfold ch21Variance
  ring

/-- 一方の群の分布を反転すると他方の群になる。任意の終端評価について。 -/
theorem ch21b_group_reflection (q δ : ℝ) (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ch21Eval (1-q) δ (-δ) N f (-x) =
      ch21Eval q δ (-δ) N (fun y => f (-y)) x := by
  induction N generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [ch21Eval]
    have ha : -x + δ = -(x + -δ) := by ring
    have hb : -x + -δ = -(x + δ) := by ring
    rw [ha, hb]
    rw [ih (x + -δ), ih (x + δ)]
    ring

/-- 全体としてどちらの符号も優先しない。単なる平均零より強い分布の対称性。 -/
theorem ch21b_mix_reflection (q δ : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    ch21bMix q δ N (fun y => f (-y)) = ch21bMix q δ N f := by
  have h1 := ch21b_group_reflection q δ N f 0
  have h2 := ch21b_group_reflection q δ N (fun y => f (-y)) 0
  simp only [neg_zero, neg_neg] at h1 h2
  unfold ch21bMix
  rw [← h1, h2]
  ring

theorem ch21b_mix_probability_bounds (q δ : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    0 ≤ ch21bMix q δ N f ∧ ch21bMix q δ N f ≤ 1 := by
  have hp := ch21_eval_probability_bounds q δ (-δ) hq h1 f hf N 0
  have hm := ch21_eval_probability_bounds (1-q) δ (-δ)
    (by linarith) (by linarith) f hf N 0
  unfold ch21bMix
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]

theorem ch21b_mix_const (q δ c : ℝ) (N : ℕ) :
    ch21bMix q δ N (fun _ => c) = c := by
  unfold ch21bMix
  simp only [ch21_eval_const]
  ring

/-- 全体の累積変位の平均は零。各群の平均が零であるとは限らない。 -/
theorem ch21b_mix_mean_zero (q δ : ℝ) (N : ℕ) :
    ch21bMix q δ N (fun y => y) = 0 := by
  unfold ch21bMix
  simp only [ch21_eval_mean, zero_add,
    ch21b_mean_complement]
  ring

/-- 一歩あたりの平均についても零。N>0 のとき物理的な平均変位と解釈する。 -/
private theorem ch21b_eval_scaled_id
    (q a b c : ℝ) (N : ℕ) (x : ℝ) :
    ch21Eval q a b N (fun y => c * y) x =
      c * ch21Eval q a b N (fun y => y) x := by
  induction N generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [ch21Eval]
    rw [ih (x + a), ih (x + b)]
    ring

theorem ch21b_mix_average_zero (q δ : ℝ) (N : ℕ) :
    ch21bMix q δ N (fun y => y / (N : ℝ)) = 0 := by
  have hf : (fun y : ℝ => y / (N : ℝ)) =
      (fun y : ℝ => (N : ℝ)⁻¹ * y) := by
    funext y
    rw [div_eq_mul_inv, mul_comm]
  rw [hf]
  unfold ch21bMix
  simp only [ch21b_eval_scaled_id, ch21_eval_mean,
    zero_add, ch21b_mean_complement]
  ring

/-- 正負の各群の一歩あたりの期待変位は +m と -m。 -/
theorem ch21b_group_average (q δ : ℝ)
    (N : ℕ) (hN : 0 < N) :
    ch21Eval q δ (-δ) N
      (fun y => y / (N : ℝ)) 0 =
        ch21Mean q δ (-δ) ∧
    ch21Eval (1 - q) δ (-δ) N
      (fun y => y / (N : ℝ)) 0 =
        -ch21Mean q δ (-δ) := by
  have hNR : 0 < (N : ℝ) := by
    exact_mod_cast hN
  have hf : (fun y : ℝ => y / (N : ℝ)) =
      (fun y : ℝ => (N : ℝ)⁻¹ * y) := by
    funext y
    rw [div_eq_mul_inv, mul_comm]
  rw [hf]
  simp only [ch21b_eval_scaled_id, ch21_eval_mean,
    zero_add, ch21b_mean_complement]
  constructor <;> field_simp [ne_of_gt hNR] <;> ring

/-! ## 21b.2　一歩あたりの累積変位の集中
    N>0 で S_N/N を評価。ε は一歩あたりの許容誤差。 -/

/-- 第21章の尾部確率を S_N/N の偏差に換算する一般補題。 -/
theorem ch21b_average_tail_bound (q a b : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) :
    ch21Eval q a b N
      (fun y => if ε ≤ |y/(N : ℝ)-ch21Mean q a b| then 1 else 0) 0 ≤
        ch21Variance q a b/((N : ℝ)*ε^2) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hf : (fun y : ℝ => if ε ≤ |y/(N : ℝ)-ch21Mean q a b|
      then (1 : ℝ) else 0) =
      (fun y : ℝ => if (N : ℝ)*ε ≤ |y-(0+(N : ℝ)*ch21Mean q a b)|
        then (1 : ℝ) else 0) := by
    funext y
    have hd : y/(N : ℝ)-ch21Mean q a b =
        (y-(N : ℝ)*ch21Mean q a b)/(N : ℝ) := by
      field_simp [ne_of_gt hNR] <;> ring
    simp only [hd, abs_div, abs_of_pos hNR,
      le_div_iff₀ hNR, zero_add,
      mul_comm ε (N : ℝ)]
  rw [hf]
  change ch21Tail q a b N 0 ((N : ℝ)*ε) ≤ _
  have ht := ch21_tail_bound q a b hq h1 N 0 ((N : ℝ)*ε) (mul_pos hNR he)
  have hratio : (N : ℝ)*ch21Variance q a b/((N : ℝ)*ε)^2 =
      ch21Variance q a b/((N : ℝ)*ε^2) := by
    field_simp [ne_of_gt hNR, ne_of_gt he] <;> ring
  rw [hratio] at ht
  exact ht

/-- 二群ごとの集中。正の m は別の補題 ch21_positive_bias_drift から得られる。 -/
theorem ch21b_group_concentration (q δ : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) :
    (ch21Eval q δ (-δ) N
      (fun y => if ε ≤ |y/(N : ℝ)-ch21Mean q δ (-δ)| then 1 else 0) 0 ≤
        ch21Variance q δ (-δ)/((N : ℝ)*ε^2)) ∧
    (ch21Eval (1-q) δ (-δ) N
      (fun y => if ε ≤ |y/(N : ℝ)+ch21Mean q δ (-δ)| then 1 else 0) 0 ≤
        ch21Variance q δ (-δ)/((N : ℝ)*ε^2)) := by
  refine ⟨ch21b_average_tail_bound q δ (-δ) hq h1 N hN ε he, ?_⟩
  have h := ch21b_average_tail_bound (1-q) δ (-δ)
    (by linarith) (by linarith) N hN ε he
  simpa only [ch21b_mean_complement,
    ch21b_variance_complement, sub_neg_eq_add] using h

/-- +m と -m の両近傍の外にある場合だけ 1 となる指示関数。
    各近傍は開区間 |S_N/N ∓ m| < ε。境界は外側に含める。 -/
def ch21bOutside (m ε : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  if ε ≤ |y/(N : ℝ)-m| ∧ ε ≤ |y/(N : ℝ)+m| then 1 else 0

/-- 混合分布のうち両方の近傍から外れる確率も v/(N ε²) 以下。
    全体の平均零に対して単一の零ドリフト模型を適用してはならない。 -/
theorem ch21b_mix_concentration (q δ : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) :
    ch21bMix q δ N (ch21bOutside (ch21Mean q δ (-δ)) ε N) ≤
      ch21Variance q δ (-δ)/((N : ℝ)*ε^2) := by
  let m := ch21Mean q δ (-δ)
  have hp (y : ℝ) : ch21bOutside m ε N y ≤
      (if ε ≤ |y/(N : ℝ)-m| then (1 : ℝ) else 0) := by
    unfold ch21bOutside
    by_cases h : ε ≤ |y/(N : ℝ)-m| ∧ ε ≤ |y/(N : ℝ)+m|
    · simp [h, h.1]
    · rw [if_neg h]
      split_ifs <;> norm_num
  have hm (y : ℝ) : ch21bOutside m ε N y ≤
      (if ε ≤ |y/(N : ℝ)+m| then (1 : ℝ) else 0) := by
    unfold ch21bOutside
    by_cases h : ε ≤ |y/(N : ℝ)-m| ∧ ε ≤ |y/(N : ℝ)+m|
    · simp [h, h.2]
    · rw [if_neg h]
      split_ifs <;> norm_num
  have hp' := ch21_eval_mono q δ (-δ) hq h1 _ _ hp N 0
  have hm' := ch21_eval_mono (1-q) δ (-δ) (by linarith) (by linarith) _ _ hm N 0
  have h := ch21b_group_concentration q δ hq h1 N hN ε he
  -- m の定義によって各群の上限と結びつけ、加えて 2 で割る。
  unfold ch21bMix
  change (ch21Eval q δ (-δ) N (ch21bOutside m ε N) 0 +
    ch21Eval (1-q) δ (-δ) N (ch21bOutside m ε N) 0)/2 ≤ _
  have hpos := hp'.trans h.1
  have hneg := hm'.trans h.2
  linarith

/-- ε<m のとき、二つの近傍はそれぞれ正・負の半直線に含まれる。 -/
theorem ch21b_neighborhood_sign (m ε x : ℝ) (he : ε < m) :
    (|x-m| < ε → 0 < x) ∧ (|x+m| < ε → x < 0) := by
  constructor
  · intro h
    have hl := (abs_lt.mp h).1
    linarith
  · intro h
    have hr := (abs_lt.mp h).2
    linarith

/-! ## 21b.3　第21章の量子履歴との接続 -/

/-- 二つの規格化準備とそれぞれの再準備 instrument を等確率で選ぶ。
    群ラベルは記録の間で保持される。単一の二モード密度行列への混合ではない。 -/
def ch21bRecordedMix (q δ : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (ch21RecordedEval (ch21Prepared q) δ (-δ) N f +
    ch21RecordedEval (ch21Prepared (1-q)) δ (-δ) N f)/2

/-- 任意の有限終端評価について二群の Born 履歴と確率木の一致。 -/
theorem ch21b_recorded_mix_eq (q δ : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (f : ℝ → ℝ) :
    ch21bRecordedMix q δ N f = ch21bMix q δ N f := by
  have hq' : 0 ≤ 1-q := by linarith
  have h1' : 1-q ≤ 1 := by linarith
  unfold ch21bRecordedMix ch21bMix
  rw [ch21_recorded_eval _ (ch21_prepared_normalized q hq h1),
    ch21_recorded_eval _ (ch21_prepared_normalized (1-q) hq' h1'),
    (ch21_prepared_weights q hq h1).1,
    (ch21_prepared_weights (1-q) hq' h1').1]

/-- 各群の集中上限を、確率木だけでなく第21章の量子履歴に適用する。 -/
theorem ch21b_recorded_group_concentration (q δ : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) :
    (ch21RecordedEval (ch21Prepared q) δ (-δ) N
      (fun y => if ε ≤ |y/(N : ℝ)-ch21Mean q δ (-δ)| then 1 else 0) ≤
        ch21Variance q δ (-δ)/((N : ℝ)*ε^2)) ∧
    (ch21RecordedEval (ch21Prepared (1-q)) δ (-δ) N
      (fun y => if ε ≤ |y/(N : ℝ)+ch21Mean q δ (-δ)| then 1 else 0) ≤
        ch21Variance q δ (-δ)/((N : ℝ)*ε^2)) := by
  have hq' : 0 ≤ 1-q := by linarith
  have h1' : 1-q ≤ 1 := by linarith
  rw [ch21_recorded_eval _ (ch21_prepared_normalized q hq h1),
    ch21_recorded_eval _ (ch21_prepared_normalized (1-q) hq' h1'),
    (ch21_prepared_weights q hq h1).1,
    (ch21_prepared_weights (1-q) hq' h1').1]
  exact ch21b_group_concentration q δ hq h1 N hN ε he

#check ch21Eval
#check ch21Mean
#check ch21Variance
#check ch21Tail

#check ch21_eval_const
#check ch21_eval_mean
#check ch21_eval_scale
#check ch21_eval_mono
#check ch21_eval_probability_bounds

#check ch21_tail_bound
#check ch21_positive_bias_drift

#check ch21RecordedEval
#check ch21_recorded_eval
#check ch21Prepared
#check ch21_prepared_normalized
#check ch21_prepared_weights


/-- 主定理：全体では方向を優先しないが、履歴群ごとに正負の集中が成立する。
    ε<m を選ぶと二群の近傍は異符号。失敗確率上限は N の逆数に比例。
    これは軸の創発や持続的偏りの力学の証明ではない。 -/
theorem ch21b_symmetric_history_certificate (q δ : ℝ) (hq : 1/2 < q)
    (h1 : q ≤ 1) (hd : 0 < δ) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (he : 0 < ε) (heSmall : ε < ch21Mean q δ (-δ)) :
    (0 < ch21Mean q δ (-δ)) ∧
    (∀ f : ℝ → ℝ, ch21bRecordedMix q δ N (fun y => f (-y)) =
      ch21bRecordedMix q δ N f) ∧
    ch21bRecordedMix q δ N (fun y => y/(N : ℝ)) = 0 ∧
    ch21bRecordedMix q δ N (ch21bOutside (ch21Mean q δ (-δ)) ε N) ≤
      ch21Variance q δ (-δ)/((N : ℝ)*ε^2) ∧
    (∀ x : ℝ, (|x-ch21Mean q δ (-δ)| < ε → 0 < x) ∧
      (|x+ch21Mean q δ (-δ)| < ε → x < 0)) := by
  have hq0 : 0 ≤ q := by linarith
  refine ⟨ch21_positive_bias_drift q δ hq hd, ?_, ?_, ?_, ?_⟩
  · intro f
    simp only [ch21b_recorded_mix_eq q δ hq0 h1]
    exact ch21b_mix_reflection q δ N f
  · rw [ch21b_recorded_mix_eq q δ hq0 h1]
    exact ch21b_mix_average_zero q δ N
  · rw [ch21b_recorded_mix_eq q δ hq0 h1]
    exact ch21b_mix_concentration q δ hq0 h1 N hN ε he
  · intro x
    exact ch21b_neighborhood_sign _ ε x heSmall

#print axioms ch21b_group_reflection
#print axioms ch21b_mix_reflection
#print axioms ch21b_mix_probability_bounds
#print axioms ch21b_mix_average_zero
#print axioms ch21b_group_average
#print axioms ch21b_average_tail_bound
#print axioms ch21b_group_concentration
#print axioms ch21b_mix_concentration
#print axioms ch21b_recorded_mix_eq
#print axioms ch21b_recorded_group_concentration
#print axioms ch21b_symmetric_history_certificate

end TemporalReconstruction
