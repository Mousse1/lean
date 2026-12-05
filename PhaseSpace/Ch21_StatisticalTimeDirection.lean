module

public import PhaseSpace.Ch18_OperationalEquivalence

/-!
# 第二十一章　保存的な方向別量子遷移と古典時間の統計的集中

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第十八章を継承し、第十九・二十章のコンパイルには依存させない。

入力：既存の質量殻、複素振幅、Born則、有限測定。二つの自由チャネルの
全共役量が等しい場合を採用する。独立反復は新しい記録を取り、同一状態を
準備し直す比較模型として具体化する。方向別の変位の較正は別途必要。

検査：反対方向の許容性、任意の Born 分岐確率の準備、有限 Kraus 測定と
独立反復の確率木との一致、任意の射影での平均・分散・集中上限。
記録数 N は古典時間でない。自由制約流の共役量に比例する変位を候補とする。
非零のドリフトは初期状態・操作・較正から与えられる条件であり、保存則
だけから方向の偏りや熱力学的時間の矢を導出するものではない。

実行：lake build +PhaseSpace.Ch21_StatisticalTimeDirection
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 21.1　方向別の許容チャネルと Born 確率 -/

/-- 対象と補助系で共役量を交換する二チャネル。反対符号でも自由質量殻は同じ。
    負の射影枝が実際に許容されるかは別の物理問題。 -/
theorem ch21_opposite_channels (b : ModelParameters) (p E : Vec3)
    (hE : onFreeMassShell b p E) :
    (∀ i, Ch5PairAllowed b p E (-E) i) ∧
    (∀ i, ch5TotalCharge E (-E) i = 0) := by
  refine ⟨ch5_pair_allowed b p E (-E) hE (shell_energy_sign_symmetry b p E hE), ?_⟩
  intro i
  rw [ch5_total_charge_constant]
  simp

/-- どちらのチャネルでも全共役量が等しいため、任意の内部行列が全量選択則を満たす。
    内積保存・完全性・実装はこの定理単独では保証されない。 -/
theorem ch21_pair_selection (E F : Vec3)
    (A : Ch2Matrix (Fin 2)) (a : Fin 3) :
    Ch5Selection (fun i => ch5TotalCharge E F i a) A := by
  intro i j h
  exfalso
  apply h
  change ch5TotalCharge E F i a = ch5TotalCharge E F j a
  rw [ch5_total_charge_constant, ch5_total_charge_constant]

/-- q は結果0の Born 確率。q の値そのものは保存則からは決まらない。 -/
def ch21Prepared (q : ℝ) : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then (Real.sqrt q : ℂ) else (Real.sqrt (1-q) : ℂ)

theorem ch21_prepared_weights (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    bornWeight (ch21Prepared q) 0 = q ∧ bornWeight (ch21Prepared q) 1 = 1-q := by
  have h0s := Real.sq_sqrt hq
  have h1s := Real.sq_sqrt (sub_nonneg.mpr h1)
  constructor
  · simp [bornWeight, ch21Prepared, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg q), h0s]
  · norm_num [bornWeight, ch21Prepared, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (1-q)), h1s]

theorem ch21_prepared_normalized (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    IsNormalized (ch21Prepared q) := by
  change totalWeight (ch21Prepared q) = 1
  unfold totalWeight
  rw [Fin.sum_univ_two, (ch21_prepared_weights q hq h1).1,
    (ch21_prepared_weights q hq h1).2]
  ring

theorem ch21_prepared_physical (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F)
    (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b p E F i)
      (fun _ => ch21Prepared q) := by
  refine ⟨?_, ?_⟩
  · have h := ch21_prepared_normalized q hq h1
    change totalWeight (ch21Prepared q) = 1 at h
    simpa [ch2TotalWeight, ch2BlockWeight] using h
  · intro z i hi
    exact (hi (ch5_pair_allowed b p E F hE hF i)).elim

theorem ch21_born_complement (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    bornWeight u 1 = 1-bornWeight u 0 := by
  change totalWeight u = 1 at hu
  rw [totalWeight, Fin.sum_univ_two] at hu
  linarith

theorem ch21_born_bounds (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    0 ≤ bornWeight u 0 ∧ bornWeight u 0 ≤ 1 := by
  refine ⟨bornWeight_nonneg u 0, ?_⟩
  have h := bornWeight_le_total u 0
  change totalWeight u = 1 at hu
  rwa [hu] at h

theorem ch21_mode_direction_probability (u : TemporalAmplitude (Fin 2))
    (hu : IsNormalized u) :
    ch14Probability ch14ModeK 0 u = bornWeight u 0 ∧
    ch14Probability ch14ModeK 1 u = 1-bornWeight u 0 := by
  exact ⟨ch14_mode_probability 0 u,
    (ch14_mode_probability 1 u).trans (ch21_born_complement u hu)⟩

/-! ## 21.2　独立反復を実現する有限量子 instrument
    K_r=|u⟩⟨r|。結果を記録し、次の試行に同じ u を準備する。
    対象単独の交換を反復する閉じたユニタリ発展ではない。
    一定の全共役量セクター内部の操作。装置の物理的実装は別途必要。 -/

def ch21ResetK (u : TemporalAmplitude (Fin 2)) (r : Fin 2) : Ch2Matrix (Fin 2) :=
  fun i j => if j = r then u i else 0

theorem ch21_reset_sandwich (u : TemporalAmplitude (Fin 2)) (r : Fin 2)
    (A : Ch2Matrix (Fin 2)) (i j : Fin 2) :
    ch14Sandwich (ch21ResetK u r) A i j = u i * A r r * star (u j) := by
  fin_cases r <;> norm_num [ch14Sandwich, ch21ResetK, Fin.sum_univ_two]

theorem ch21_reset_trace (u : TemporalAmplitude (Fin 2))
    (hu : IsNormalized u)
    (r : Fin 2) (A : Ch2Matrix (Fin 2)) :
    ch2Trace (ch14Sandwich (ch21ResetK u r) A) =
      (A r r).re := by
  have he (i : Fin 2) :
      (u i * A r r * star (u i)).re =
        bornWeight u i * (A r r).re := by
    rw [show u i * A r r * star (u i) =
      (u i * star (u i)) * A r r by ring,
      ch2_mul_star_self]
    simp only [Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, bornWeight]
  unfold ch2Trace
  simp_rw [ch21_reset_sandwich, he]
  rw [← Finset.sum_mul]
  change totalWeight u * (A r r).re = (A r r).re
  rw [show totalWeight u = 1 from hu, one_mul]

theorem ch21_reset_complete (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    Ch14Complete (ch21ResetK u) := by
  intro A
  calc
    _ = ∑ r : Fin 2, ch2Trace (ch14Sandwich (ch21ResetK u r) A) := by
      simp_rw [ch14_sandwich_trace]
    _ = ∑ r : Fin 2, (A r r).re := by
      simp_rw [ch21_reset_trace u hu]
    _ = _ := rfl

theorem ch21_reset_outer (u : TemporalAmplitude (Fin 2)) (r : Fin 2) :
    ch14Sandwich (ch21ResetK u r) (ch2Outer u) =
      ch14ScaleMatrix (bornWeight u r) (ch2Outer u) := by
  funext i j
  rw [ch21_reset_sandwich]
  change u i * (u r * star (u r)) * star (u j) =
    (bornWeight u r : ℂ) * (u i * star (u j))
  rw [ch2_mul_star_self]
  unfold bornWeight
  ring

theorem ch21_scale_compose (s t : ℝ) (A : Ch2Matrix (Fin 2)) :
    ch14ScaleMatrix s (ch14ScaleMatrix t A) = ch14ScaleMatrix (s*t) A := by
  funext i j
  simp [ch14ScaleMatrix, Complex.ofReal_mul] <;> ring

def ch21ResetStep (u : TemporalAmplitude (Fin 2)) : Ch18Step (Fin 2) Unit (Fin 2) :=
  ch18SingleStep (fun _ => ch21ResetK u)

theorem ch21_reset_valid (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    Ch18Valid (ch21ResetStep u) :=
  ch18_single_valid (fun _ : Unit => ch21ResetK u) (fun _ => ch21_reset_complete u hu)

/-! ## 21.3　二方向の有限確率木とモーメント
    a,b は任意の射影方向での一回の変位。q は結果0の確率。
    x は初期値。n は記録数で、経過時刻ではない。 -/

def ch21Eval (q a b : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n+1, f, x => q * ch21Eval q a b n f (x+a) +
      (1-q) * ch21Eval q a b n f (x+b)

def ch21Mean (q a b : ℝ) : ℝ := q*a+(1-q)*b

def ch21Variance (q a b : ℝ) : ℝ := q*(1-q)*(a-b)^2

theorem ch21_eval_const (q a b c : ℝ) (n : ℕ) (x : ℝ) :
    ch21Eval q a b n (fun _ => c) x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [ch21Eval, ih]
    ring

theorem ch21_eval_scale (q a b c : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ch21Eval q a b n (fun y => c*f y) x = c*ch21Eval q a b n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [ch21Eval, ih]
    ring

theorem ch21_eval_mono (q a b : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (f g : ℝ → ℝ) (h : ∀ y, f y ≤ g y) (n : ℕ) (x : ℝ) :
    ch21Eval q a b n f x ≤ ch21Eval q a b n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    simp only [ch21Eval]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (x+a)) hq)
      (mul_le_mul_of_nonneg_left (ih (x+b)) (sub_nonneg.mpr h1))

theorem ch21_eval_probability_bounds (q a b : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ ch21Eval q a b n f x ∧ ch21Eval q a b n f x ≤ 1 := by
  constructor
  · have h := ch21_eval_mono q a b hq h1 (fun _ => 0) f (fun y => (hf y).1) n x
    rwa [ch21_eval_const] at h
  · have h := ch21_eval_mono q a b hq h1 f (fun _ => 1) (fun y => (hf y).2) n x
    rwa [ch21_eval_const] at h

theorem ch21_eval_mean (q a b : ℝ) (n : ℕ) (x : ℝ) :
    ch21Eval q a b n (fun y => y) x = x+(n : ℝ)*ch21Mean q a b := by
  induction n generalizing x with
  | zero => simp [ch21Eval]
  | succ n ih =>
    simp only [ch21Eval, ih, Nat.cast_succ, ch21Mean]
    ring

/-- 任意の中心 c まわりの二乗モーメント。確率的な解釈には 0≤q≤1 を使う。 -/
theorem ch21_eval_square (q a b c : ℝ) (n : ℕ) (x : ℝ) :
    ch21Eval q a b n (fun y => (y-c)^2) x =
      (x+(n : ℝ)*ch21Mean q a b-c)^2+(n : ℝ)*ch21Variance q a b := by
  induction n generalizing x with
  | zero => simp [ch21Eval]
  | succ n ih =>
    simp only [ch21Eval, ih, Nat.cast_succ, ch21Mean, ch21Variance]
    ring

theorem ch21_eval_variance (q a b : ℝ) (n : ℕ) (x : ℝ) :
    ch21Eval q a b n (fun y => (y-(x+(n : ℝ)*ch21Mean q a b))^2) x =
      (n : ℝ)*ch21Variance q a b := by
  rw [ch21_eval_square]
  ring

/-! ## 21.4　第十八章の全履歴確率との厳密な接続 -/

def ch21Accum (a b : ℝ) : List (Fin 2) → ℝ
  | [] => 0
  | r::rs => (if r = 0 then a else b) + ch21Accum a b rs

/-- 量子 instrument の終端評価と独立二分岐の期待値が一致する。
    非規格化入力 w|u⟩⟨u| も扱う。物理確率としては w≥0 を要求する。
    ch18TreeWeight の past は最新結果が先頭。ここでは変位の和だけを評価する。 -/
theorem ch21_quantum_tree (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (a b x : ℝ) (f : ℝ → ℝ) (n : ℕ) (past : List (Fin 2)) (w : ℝ) :
    ch18TreeWeight (ch21ResetStep u) (fun _ => ())
      (fun h => f (x+ch21Accum a b h)) n past (ch14ScaleMatrix w (ch2Outer u)) =
      w*ch21Eval (bornWeight u 0) a b n f (x+ch21Accum a b past) := by
  induction n generalizing past w with
  | zero =>
    simp only [ch18TreeWeight, ch21Eval, ch14_scale_trace, ch2_outer_trace,
      show totalWeight u = 1 from hu, mul_one]
    ring
  | succ n ih =>
    simp only [ch18TreeWeight]
    calc
      _ = ∑ r : Fin 2, (w*bornWeight u r)*
          ch21Eval (bornWeight u 0) a b n f (x+ch21Accum a b (r::past)) := by
        apply Finset.sum_congr rfl
        intro r _
        change ch18TreeWeight (ch21ResetStep u) (fun _ => ())
          (fun h => f (x+ch21Accum a b h)) n (r::past)
          (ch14Sandwich (ch21ResetK u r) (ch14ScaleMatrix w (ch2Outer u))) = _
        rw [ch18_sandwich_scale, ch21_reset_outer, ch21_scale_compose]
        exact ih (r::past) (w*bornWeight u r)
      _ = _ := by
        rw [Fin.sum_univ_two, ch21_born_complement u hu]
        have h0 : x+ch21Accum a b (0::past) = (x+ch21Accum a b past)+a := by
          simp [ch21Accum] <;> ring
        have h1 : x+ch21Accum a b (1::past) = (x+ch21Accum a b past)+b := by
          norm_num [ch21Accum] <;> ring
        rw [h0, h1]
        simp only [ch21Eval]
        ring

/-! ## 21.5　集中不等式・進行方向の反転の抑制 -/

def ch21Tail (q a b : ℝ) (n : ℕ) (x ε : ℝ) : ℝ :=
  ch21Eval q a b n (fun y => if ε ≤ |y-(x+(n : ℝ)*ch21Mean q a b)| then 1 else 0) x

theorem ch21_tail_bound (q a b : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (n : ℕ) (x ε : ℝ) (he : 0 < ε) :
    ch21Tail q a b n x ε ≤ (n : ℝ)*ch21Variance q a b/ε^2 := by
  let c := x+(n : ℝ)*ch21Mean q a b
  have hp (y : ℝ) : ε^2*(if ε ≤ |y-c| then (1 : ℝ) else 0) ≤ (y-c)^2 := by
    by_cases h : ε ≤ |y-c|
    · rw [if_pos h, mul_one]
      have hs := pow_le_pow_left₀ he.le h 2
      rwa [sq_abs] at hs
    · rw [if_neg h, mul_zero]
      exact sq_nonneg _
  have h := ch21_eval_mono q a b hq h1 _ _ hp n x
  rw [ch21_eval_scale] at h
  change ε^2 * ch21Tail q a b n x ε ≤ _ at h
  rw [show ch21Eval q a b n (fun y => (y-c)^2) x =
    (n : ℝ)*ch21Variance q a b from ch21_eval_variance q a b n x] at h
  apply (le_div_iff₀ (sq_pos_of_ne_zero (ne_of_gt he))).mpr
  simpa only [mul_comm (ch21Tail q a b n x ε)] using h

def ch21Reverse (q a b : ℝ) (n : ℕ) : ℝ :=
  ch21Eval q a b n (fun y => if y ≤ 0 then 1 else 0) 0

/-- 非正の累積変位（停止を含む）の確率。非零の正ドリフトが必要。
    途中で一度でも逆行する確率ではない。 -/
theorem ch21_reverse_bound (q a b : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (n : ℕ) (hn : 0 < n) (hm : 0 < ch21Mean q a b) :
    ch21Reverse q a b n ≤ ch21Variance q a b/((n : ℝ)*(ch21Mean q a b)^2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := (n : ℝ)*ch21Mean q a b
  have hc : 0 < c := mul_pos hnR hm
  have hle (y : ℝ) : (if y ≤ 0 then (1 : ℝ) else 0) ≤
      (if c ≤ |y-(0+(n : ℝ)*ch21Mean q a b)|
        then 1 else 0) := by
    by_cases hy : y ≤ 0
    · have habs : c ≤ |y-c| := by
        rw [abs_of_nonpos (by linarith : y-c ≤ 0)]
        linarith
      have ht : c ≤ |y-(0+(n : ℝ)*ch21Mean q a b)| := by
        simpa [c] using habs
      simp only [if_pos hy, if_pos ht, le_refl]
    · simp only [if_neg hy]
      split_ifs <;> norm_num
  have hh : ch21Reverse q a b n ≤ ch21Tail q a b n 0 c :=
    ch21_eval_mono q a b hq h1 _ _ hle n 0
  apply le_trans hh
  have ht := ch21_tail_bound q a b hq h1 n 0 c hc
  have he : (n : ℝ)*ch21Variance q a b/c^2 =
      ch21Variance q a b/((n : ℝ)*(ch21Mean q a b)^2) := by
    dsimp [c]
    field_simp [ne_of_gt hnR, ne_of_gt hm] <;> ring
  rwa [he] at ht

/-! ## 21.6　三次元の時間的変位の射影
    d0,d1 は同一記録過程の三次元変位。自由制約流の候補なら d_i=s E_i。
    各方向の期待値・分散を同一の q から与える。 -/

def ch21VectorMean (q : ℝ) (d0 d1 : Vec3) : Vec3 := q • d0 + (1-q) • d1

theorem ch21_project_mean (q : ℝ) (d0 d1 n : Vec3) :
    dot3 n (ch21VectorMean q d0 d1) = ch21Mean q (dot3 n d0) (dot3 n d1) := by
  unfold ch21VectorMean ch21Mean
  rw [dot3_add_right, dot3_smul_right, dot3_smul_right]

/-- 自由流に合わせた変位候補の平均。s の正値・共通化・物理的較正は入力。 -/
theorem ch21_flow_candidate_mean (q s : ℝ) (E F : Vec3) :
    ch21VectorMean q (s • E) (s • F) = s • ch21VectorMean q E F := by
  funext i
  simp [ch21VectorMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem ch21_project_variance (q : ℝ) (d0 d1 n : Vec3) (N : ℕ) :
    ch21Eval q (dot3 n d0) (dot3 n d1) N
      (fun y => (y-(N : ℝ)*dot3 n (ch21VectorMean q d0 d1))^2) 0 =
      (N : ℝ)*q*(1-q)*(dot3 n d0-dot3 n d1)^2 := by
  rw [ch21_project_mean]
  have h := ch21_eval_variance q (dot3 n d0) (dot3 n d1) N 0
  rw [zero_add] at h
  rw [h]
  unfold ch21Variance
  ring

theorem ch21_opposite_moments (q δ : ℝ) :
    ch21Mean q δ (-δ) = δ*(2*q-1) ∧
    ch21Variance q δ (-δ) = 4*δ^2*q*(1-q) := by
  unfold ch21Mean ch21Variance
  constructor <;> ring

theorem ch21_unbiased_no_drift (δ : ℝ) : ch21Mean (1/2) δ (-δ) = 0 := by
  rw [(ch21_opposite_moments (1/2) δ).1]
  ring

theorem ch21_positive_bias_drift (q δ : ℝ) (hq : 1/2 < q) (hd : 0 < δ) :
    0 < ch21Mean q δ (-δ) := by
  rw [(ch21_opposite_moments q δ).1]
  exact mul_pos hd (by linarith)

/-- 三次元平均の大きさが零でなければその方向の射影は正。
    正規化ベクトルを時計と物理的に同定したものではない。 -/
theorem ch21_mean_direction_positive (q : ℝ) (d0 d1 : Vec3)
    (h : ch21VectorMean q d0 d1 ≠ 0) :
    0 < ch21Mean q (dot3 (ch21VectorMean q d0 d1) d0)
      (dot3 (ch21VectorMean q d0 d1) d1) := by
  rw [← ch21_project_mean]
  change 0 < normSquared (ch21VectorMean q d0 d1)
  apply lt_of_le_of_ne (normSquared_nonneg _)
  intro hz
  exact h (dot3_self_eq_zero _ hz.symm)

/-- 規格化された初期状態から出発する、第十八章の実際の有限比較 instrument。 -/
def ch21RecordedEval (u : TemporalAmplitude (Fin 2)) (a b : ℝ)
    (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ch18TreeWeight (ch21ResetStep u) (fun _ => ()) (fun h => f (ch21Accum a b h))
    N [] (ch2Outer u)

theorem ch21_recorded_eval (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (a b : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    ch21RecordedEval u a b N f = ch21Eval (bornWeight u 0) a b N f 0 := by
  have h := ch21_quantum_tree u hu a b 0 f N [] 1
  have hone : ch14ScaleMatrix 1 (ch2Outer u) = ch2Outer u := by
    funext i j
    simp [ch14ScaleMatrix]
  rw [hone] at h
  simpa [ch21RecordedEval, ch21Accum] using h

/-- 量子履歴の Born 重みに対する非正変位の上限。古典確率の木だけの定理ではない。
    非零平均・独立反復 instrument・変位ラベルの物理的同定は別条件。 -/
theorem ch21_quantum_reverse_bound (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u)
    (d0 d1 n : Vec3) (N : ℕ) (hN : 0 < N)
    (hm : 0 < dot3 n (ch21VectorMean (bornWeight u 0) d0 d1)) :
    ch21RecordedEval u (dot3 n d0) (dot3 n d1) N (fun y => if y ≤ 0 then 1 else 0) ≤
      ch21Variance (bornWeight u 0) (dot3 n d0) (dot3 n d1) /
        ((N : ℝ)*(dot3 n (ch21VectorMean (bornWeight u 0) d0 d1))^2) := by
  rw [ch21_project_mean] at hm
  rw [ch21_recorded_eval u hu, ch21_project_mean]
  exact ch21_reverse_bound _ _ _ (ch21_born_bounds u hu).1 (ch21_born_bounds u hu).2 N hN hm

/-- 自由流に対応する変位候補 s E を選んだ場合の時計射影の変化。 -/
theorem ch21_flow_candidate_clock (n T E : Vec3) (s : ℝ) :
    clockProjection n (T+s • E) - clockProjection n T = s*energyProjection n E := by
  simpa only [energyProjection, dot3_smul_right] using ch6_clock_increment n T (s • E)

/-! ## 21.7　独立な物理的同定を要求する未決仕様 -/

/-- 物理的な時空変位の統計が、指定した有限量子履歴に一致するかの検査。
    actual は独立に定める実測の終端評価。全射影・全有限回数を要求する。
    保存的物理実装、相互作用の局所性、環境準備、時計較正は別途必要。
    Goal の成立そのものはここでは証明しない。 -/
def Ch21PhysicalDirectionGoal {S : Type} (physical : S → Prop)
    (u : S → TemporalAmplitude (Fin 2)) (d0 d1 : S → Vec3)
    (actual : S → Vec3 → ℕ → (ℝ → ℝ) → ℝ) : Prop :=
  (∃ s, physical s ∧ ch21VectorMean (bornWeight (u s) 0) (d0 s) (d1 s) ≠ 0) ∧
  ∀ s, physical s → IsNormalized (u s) ∧
    ∀ n N f, actual s n N f =
      ch21Eval (bornWeight (u s) 0) (dot3 n (d0 s)) (dot3 n (d1 s)) N f 0

#print axioms ch21_opposite_channels
#print axioms ch21_pair_selection
#print axioms ch21_prepared_weights
#print axioms ch21_prepared_physical
#print axioms ch21_reset_complete
#print axioms ch21_reset_valid
#print axioms ch21_eval_probability_bounds
#print axioms ch21_eval_mean
#print axioms ch21_eval_variance
#print axioms ch21_quantum_tree
#print axioms ch21_tail_bound
#print axioms ch21_reverse_bound
#print axioms ch21_project_mean
#print axioms ch21_flow_candidate_mean
#print axioms ch21_project_variance
#print axioms ch21_opposite_moments
#print axioms ch21_unbiased_no_drift
#print axioms ch21_mean_direction_positive
#print axioms ch21_recorded_eval
#print axioms ch21_quantum_reverse_bound
#print axioms ch21_flow_candidate_clock

end TemporalReconstruction
