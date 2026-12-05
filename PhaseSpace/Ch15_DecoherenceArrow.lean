module

public import PhaseSpace.Ch14_QuantumMeasurement

/-!
# 第五部　量子測定・相関・統計的時間
# 第十五章　デコヒーレンス・保存則・統計的な時間の矢

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第一〜十四章の有限時間側量子構造を継承する。

* 環境との相関を形成した振幅から部分系の密度行列を構成する。
* 記録状態の重なりで非対角成分が変わる。全体系の純粋性とは区別する。
* 線形エントロピーを用いる。von Neumann / 熱力学的エントロピーではない。
* 独立な規格化記録の追加による単調性は条件付きであり、一般の可逆操作で
  エントロピーが増大するとは主張しない。記録消去の反例を与える。
* エネルギー移動は局所混合化の必要条件ではない。エネルギーの大きさだけで
  相互作用強度やコヒーレンスの寿命は決まらない。
* 記録の追加回数は古典時刻ではない。時計読みとの物理同定は未決仕様。

実行：lake build +PhaseSpace.Ch15_DecoherenceArrow
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 15.1　一般の有限環境と縮約状態 -/

def ch15Joint {I R : Type} (u : TemporalAmplitude I)
    (v : I → TemporalAmplitude R) : TemporalAmplitude (I × R) :=
  fun z => u z.1 * v z.1 z.2

def ch15Reduced {I R : Type} [Fintype R] (w : TemporalAmplitude (I × R)) : Ch2Matrix I :=
  fun i j => ∑ r, w (i,r) * star (w (j,r))

def ch15Overlap {I R : Type} [Fintype R] (v : I → TemporalAmplitude R) (i j : I) : ℂ :=
  temporalInner (v j) (v i)

theorem ch15_reduced_factor {I R : Type} [Fintype R] (u : TemporalAmplitude I)
    (v : I → TemporalAmplitude R) (i j : I) :
    ch15Reduced (ch15Joint u v) i j = ch2Outer u i j * ch15Overlap v i j := by
  unfold ch15Reduced ch15Joint ch2Outer ch15Overlap temporalInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [star_mul]
  ring

theorem ch15_overlap_self {I R : Type} [Fintype R] (v : I → TemporalAmplitude R)
    (hv : ∀ i, IsNormalized (v i)) (i : I) : ch15Overlap v i i = 1 := by
  unfold ch15Overlap
  rw [temporalInner_self]
  have h : totalWeight (v i) = 1 := hv i
  rw [h] <;> norm_num

theorem ch15_overlap_bound {I R : Type} [Fintype R] (v : I → TemporalAmplitude R)
    (hv : ∀ i, IsNormalized (v i)) (i j : I) : ‖ch15Overlap v i j‖^2 ≤ 1 := by
  have h := ch10_cauchy_schwarz (v j) (v i)
  have hi : totalWeight (v i) = 1 := hv i
  have hj : totalWeight (v j) = 1 := hv j
  rw [hi, hj, one_mul] at h
  exact h

theorem ch15_overlap_conjugate {I R : Type} [Fintype R] (v : I → TemporalAmplitude R)
    (i j : I) : star (ch15Overlap v i j) = ch15Overlap v j i :=
  ch10_inner_conjugate (v j) (v i)

theorem ch15_reduced_diagonal {I R : Type} [Fintype R] (u : TemporalAmplitude I)
    (v : I → TemporalAmplitude R) (hv : ∀ i, IsNormalized (v i)) (i : I) :
    ch15Reduced (ch15Joint u v) i i = ch2Outer u i i := by
  rw [ch15_reduced_factor, ch15_overlap_self v hv i, mul_one]

theorem ch15_reduced_orthogonal {I R : Type} [Fintype R] (u : TemporalAmplitude I)
    (v : I → TemporalAmplitude R) (i j : I) (h : ch15Overlap v i j = 0) :
    ch15Reduced (ch15Joint u v) i j = 0 := by
  rw [ch15_reduced_factor, h, mul_zero]

theorem ch15_reduced_same_record {I R : Type} [Fintype R] (u : TemporalAmplitude I)
    (v : TemporalAmplitude R) (hv : IsNormalized v) :
    ch15Reduced (ch15Joint u (fun _ => v)) = ch2Outer u := by
  funext i j
  rw [ch15_reduced_factor]
  have h : ch15Overlap (fun _ : I => v) i j = 1 := by
    unfold ch15Overlap
    rw [temporalInner_self, show totalWeight v = 1 from hv] <;> norm_num
  rw [h, mul_one]

theorem ch15_joint_weight {I R : Type} [Fintype I] [Fintype R] (u : TemporalAmplitude I)
    (v : I → TemporalAmplitude R) (hv : ∀ i, IsNormalized (v i)) :
    totalWeight (ch15Joint u v) = totalWeight u := by
  unfold totalWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ r : R, bornWeight u i * bornWeight (v i) r := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [bornWeight, ch15Joint, norm_mul, mul_pow]
    _ = bornWeight u i * totalWeight (v i) := by
      simp only [totalWeight, Finset.mul_sum]
    _ = _ := by rw [show totalWeight (v i) = 1 from hv i, mul_one]

theorem ch15_reduced_hermitian {I R : Type} [Fintype R] (w : TemporalAmplitude (I × R)) :
    Ch14Hermitian (ch15Reduced w) := by
  intro i j
  unfold ch15Reduced
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact ch2_outer_hermitian (fun k => w (k,r)) i j

theorem ch15_reduced_trace {I R : Type} [Fintype I] [Fintype R]
    (w : TemporalAmplitude (I × R)) : ch2Trace (ch15Reduced w) = totalWeight w := by
  unfold ch2Trace ch15Reduced totalWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [ch2_mul_star_self, Complex.ofReal_re] <;> rfl

theorem ch15_reduced_quadratic {I R : Type} [Fintype I] [Fintype R]
    (w : TemporalAmplitude (I × R)) (a : TemporalAmplitude I) :
    ch2Quadratic (ch15Reduced w) a = ∑ r : R, ch2Quadratic (ch2Outer (fun i => w (i,r))) a := by
  unfold ch2Quadratic ch15Reduced ch2Outer
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i : I, ∑ r : R, ∑ j : I,
        star (a i) * (w (i,r) * star (w (j,r))) * a j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem ch15_reduced_positive {I R : Type} [Fintype I] [Fintype R]
    (w : TemporalAmplitude (I × R)) : Ch14Positive (ch15Reduced w) := by
  intro a
  rw [ch15_reduced_quadratic, Complex.re_sum]
  exact Finset.sum_nonneg (fun r _ => ch2_outer_positive (fun i => w (i,r)) a)

theorem ch15_reduced_normalized {I R : Type} [Fintype I] [Fintype R]
    (w : TemporalAmplitude (I × R)) (hw : IsNormalized w) :
    ch2Trace (ch15Reduced w) = 1 := (ch15_reduced_trace w).trans hw

theorem ch15_local_charge_fixed {I R : Type} [Fintype I] [Fintype R]
    (u : TemporalAmplitude I) (v : I → TemporalAmplitude R) (hv : ∀ i, IsNormalized (v i))
    (q : I → ℝ) :
    (∑ i, q i * (ch15Reduced (ch15Joint u v) i i).re) = ch5Expectation q u := by
  rw [ch5_expectation_formula]
  apply Finset.sum_congr rfl
  intro i _
  rw [ch15_reduced_diagonal u v hv i, ch2Outer, ch2_mul_star_self, Complex.ofReal_re] <;> rfl

/-! ## 15.2　純粋性と線形エントロピー
Hermitian 行列では成分の絶対値二乗和は Tr(ρ²) に等しい。
ここでは二乗和を直接定義し、規格化された縮約状態で使用する。 -/

def ch15Purity {I : Type} [Fintype I] (A : Ch2Matrix I) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

def ch15LinearEntropy {I : Type} [Fintype I] (A : Ch2Matrix I) : ℝ := 1 - ch15Purity A

theorem ch15_outer_entry_norm {I : Type} (u : TemporalAmplitude I) (i j : I) :
    ‖ch2Outer u i j‖^2 = bornWeight u i * bornWeight u j := by
  simp [ch2Outer, bornWeight, norm_mul, norm_star, mul_pow]

theorem ch15_pure_purity {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    ch15Purity (ch2Outer u) = totalWeight u ^ 2 := by
  unfold ch15Purity
  simp_rw [ch15_outer_entry_norm]
  simp_rw [← Finset.mul_sum]
  change (∑ i, bornWeight u i * totalWeight u) = _
  rw [← Finset.sum_mul, ← totalWeight, pow_two]

theorem ch15_pure_entropy_zero {I : Type} [Fintype I] (u : TemporalAmplitude I)
    (hu : IsNormalized u) : ch15LinearEntropy (ch2Outer u) = 0 := by
  unfold ch15LinearEntropy
  rw [ch15_pure_purity, show totalWeight u = 1 from hu] <;> norm_num

theorem ch15_joint_entropy_zero {I R : Type} [Fintype I] [Fintype R]
    (u : TemporalAmplitude I) (v : I → TemporalAmplitude R)
    (hu : IsNormalized u) (hv : ∀ i, IsNormalized (v i)) :
    ch15LinearEntropy (ch2Outer (ch15Joint u v)) = 0 :=
  ch15_pure_entropy_zero _ ((ch15_joint_weight u v hv).trans hu)

theorem ch15_reduced_entry_norm {I R : Type} [Fintype R] (u : TemporalAmplitude I)
    (v : I → TemporalAmplitude R) (i j : I) :
    ‖ch15Reduced (ch15Joint u v) i j‖^2 =
      (bornWeight u i * bornWeight u j) * ‖ch15Overlap v i j‖^2 := by
  rw [ch15_reduced_factor, norm_mul, mul_pow, ch15_outer_entry_norm]

theorem ch15_overlap_norm_swap {I R : Type} [Fintype R] (v : I → TemporalAmplitude R)
    (i j : I) : ‖ch15Overlap v j i‖ = ‖ch15Overlap v i j‖ := by
  rw [← ch15_overlap_conjugate v i j, norm_star]

/-- 二モードでは S_L=2 p₀p₁(1-|γ|²)。 -/
theorem ch15_binary_entropy {R : Type} [Fintype R] (u : TemporalAmplitude (Fin 2))
    (v : Fin 2 → TemporalAmplitude R) (hu : IsNormalized u) (hv : ∀ i, IsNormalized (v i)) :
    ch15LinearEntropy (ch15Reduced (ch15Joint u v)) =
      2 * bornWeight u 0 * bornWeight u 1 * (1 - ‖ch15Overlap v 0 1‖^2) := by
  have hw : bornWeight u 0 + bornWeight u 1 = 1 := by
    simpa only [IsNormalized, totalWeight, Fin.sum_univ_two] using hu
  unfold ch15LinearEntropy ch15Purity
  simp only [Fin.sum_univ_two, ch15_reduced_entry_norm, ch15_overlap_self v hv, norm_one, one_pow, mul_one]
  rw [ch15_overlap_norm_swap v 0 1]
  have hsq := congrArg (fun x : ℝ => x^2) hw
  norm_num at hsq
  nlinarith [hsq]

theorem ch15_binary_entropy_nonneg {R : Type} [Fintype R] (u : TemporalAmplitude (Fin 2))
    (v : Fin 2 → TemporalAmplitude R) (hu : IsNormalized u) (hv : ∀ i, IsNormalized (v i)) :
    0 ≤ ch15LinearEntropy (ch15Reduced (ch15Joint u v)) := by
  rw [ch15_binary_entropy u v hu hv]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bornWeight_nonneg u 0))
    (bornWeight_nonneg u 1)) (sub_nonneg.mpr (ch15_overlap_bound v hv 0 1))

theorem ch15_binary_entropy_strict {R : Type} [Fintype R] (u : TemporalAmplitude (Fin 2))
    (v : Fin 2 → TemporalAmplitude R) (hu : IsNormalized u) (hv : ∀ i, IsNormalized (v i))
    (h0 : 0 < bornWeight u 0) (h1 : 0 < bornWeight u 1) (hg : ‖ch15Overlap v 0 1‖^2 < 1) :
    0 < ch15LinearEntropy (ch15Reduced (ch15Joint u v)) := by
  rw [ch15_binary_entropy u v hu hv]
  exact mul_pos (mul_pos (mul_pos (by norm_num) h0) h1) (sub_pos.mpr hg)

/-! ## 15.3　独立記録と条件付き単調性
積記録の重なりは積になる。記録を保持し、新しい規格化環境と相関する場合のみ。
記録番号 n は外部時間・時計の読みではない。 -/

def ch15ProductRecord {I R T : Type} (v : I → TemporalAmplitude R)
    (w : I → TemporalAmplitude T) : I → TemporalAmplitude (R × T) :=
  fun i z => v i z.1 * w i z.2

theorem ch15_product_overlap {I R T : Type} [Fintype R] [Fintype T]
    (v : I → TemporalAmplitude R) (w : I → TemporalAmplitude T) (i j : I) :
    ch15Overlap (ch15ProductRecord v w) i j = ch15Overlap v i j * ch15Overlap w i j := by
  unfold ch15Overlap temporalInner ch15ProductRecord
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [star_mul]
  ring

theorem ch15_product_record_normalized {I R T : Type} [Fintype R] [Fintype T]
    (v : I → TemporalAmplitude R) (w : I → TemporalAmplitude T)
    (hv : ∀ i, IsNormalized (v i)) (hw : ∀ i, IsNormalized (w i)) (i : I) :
    IsNormalized (ch15ProductRecord v w i) := by
  have h := ch15_product_overlap v w i i
  rw [ch15_overlap_self v hv i, ch15_overlap_self w hw i, mul_one] at h
  unfold ch15Overlap at h
  rw [temporalInner_self] at h
  change totalWeight (ch15ProductRecord v w i) = 1
  exact_mod_cast h

theorem ch15_independent_record_entropy {R T : Type} [Fintype R] [Fintype T]
    (u : TemporalAmplitude (Fin 2)) (v : Fin 2 → TemporalAmplitude R)
    (w : Fin 2 → TemporalAmplitude T) (hu : IsNormalized u)
    (hv : ∀ i, IsNormalized (v i)) (hw : ∀ i, IsNormalized (w i)) :
    ch15LinearEntropy (ch15Reduced (ch15Joint u v)) ≤
      ch15LinearEntropy (ch15Reduced (ch15Joint u (ch15ProductRecord v w))) := by
  rw [ch15_binary_entropy u v hu hv,
    ch15_binary_entropy u _ hu (ch15_product_record_normalized v w hv hw),
    ch15_product_overlap, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (bornWeight_nonneg u 0)) (bornWeight_nonneg u 1))
  have h := mul_le_mul_of_nonneg_left (ch15_overlap_bound w hw 0 1)
    (sq_nonneg ‖ch15Overlap v 0 1‖)
  rw [mul_one] at h
  linarith

/-- 各追加記録の重なりの絶対値二乗を r n とした累積因子。 -/
def ch15VisibilitySq (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ch15VisibilitySq r n * r n

def ch15EntropyAfter (p0 p1 : ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  2*p0*p1*(1-ch15VisibilitySq r n)

theorem ch15_visibility_nonneg (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (n : ℕ) :
    0 ≤ ch15VisibilitySq r n := by
  induction n with
  | zero => norm_num [ch15VisibilitySq]
  | succ n ih => exact mul_nonneg ih (hr n)

theorem ch15_visibility_step (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (n : ℕ) :
    ch15VisibilitySq r (n+1) ≤ ch15VisibilitySq r n := by
  change ch15VisibilitySq r n * r n ≤ ch15VisibilitySq r n
  have h := mul_le_mul_of_nonneg_left (hr n).2 (ch15_visibility_nonneg r (fun k => (hr k).1) n)
  simpa only [mul_one] using h

theorem ch15_entropy_step (p0 p1 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (n : ℕ) :
    ch15EntropyAfter p0 p1 r n ≤ ch15EntropyAfter p0 p1 r (n+1) := by
  unfold ch15EntropyAfter
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (ch15_visibility_step r hr n) 1)
    (mul_nonneg (mul_nonneg (by norm_num) h0) h1)

theorem ch15_entropy_monotone (p0 p1 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) :
    Monotone (ch15EntropyAfter p0 p1 r) :=
  monotone_nat_of_le_succ (ch15_entropy_step p0 p1 h0 h1 r hr)

/-! ## 15.4　保存的記録と消去の反例
第十四章の制御コピーは逆操作で元に戻る。
全体系の純粋性・保存則と局所エントロピーの増減は両立する。 -/

theorem ch15_reduce_binary (w : TemporalAmplitude (Fin 2 × Fin 2)) :
    ch15Reduced w = ch14Reduced w := rfl

theorem ch15_blank_reduced (u : TemporalAmplitude (Fin 2)) :
    ch15Reduced (ch14Blank u) = ch2Outer u := by
  funext i j
  norm_num [ch15Reduced, ch14Blank, ch2Outer, Fin.sum_univ_two]

theorem ch15_copy_entropy (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Blank u))) =
      2 * bornWeight u 0 * bornWeight u 1 := by
  have h : bornWeight u 0 + bornWeight u 1 = 1 := by
    simpa only [IsNormalized, totalWeight, Fin.sum_univ_two] using hu
  rw [ch15_reduce_binary]
  unfold ch15LinearEntropy ch15Purity
  simp only [Fin.sum_univ_two, ch14_record_dephase]
  norm_num [ch15_outer_entry_norm] <;> nlinarith [congrArg (fun x : ℝ => x^2) h]

theorem ch15_erasure_entropy (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Copy (ch14Blank u)))) = 0 := by
  rw [ch14_copy_involution, ch15_blank_reduced]
  exact ch15_pure_entropy_zero u hu

theorem ch15_record_erase_example :
    ch15LinearEntropy (ch15Reduced (ch14Blank ch5Output)) = 0 ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Blank ch5Output))) = 288/625 ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Copy (ch14Blank ch5Output)))) = 0 := by
  refine ⟨?_, ?_, ch15_erasure_entropy ch5Output ch5_output_weight⟩
  · rw [ch15_blank_reduced]
    exact ch15_pure_entropy_zero ch5Output ch5_output_weight
  · rw [ch15_copy_entropy ch5Output ch5_output_weight, ch5_output_probability_zero,
      ch5_output_probability_one]
    norm_num

theorem ch15_record_global_pure (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    ch15LinearEntropy (ch2Outer (ch14Copy (ch14Blank u))) = 0 :=
  ch15_pure_entropy_zero _ (ch14_copy_record_normalized u hu)

theorem ch15_record_charge_and_entropy (q : Fin 2 → Vec3) (d : Vec3) :
    (∀ a : Fin 3, ch5Expectation (fun z : Fin 2 × Fin 2 => q z.1 a + d a)
      (ch14Copy (ch14Blank ch5Output)) =
        ch5Expectation (fun z : Fin 2 × Fin 2 => q z.1 a + d a) (ch14Blank ch5Output)) ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Blank ch5Output))) = 288/625 ∧
    ch15LinearEntropy (ch2Outer (ch14Copy (ch14Blank ch5Output))) = 0 :=
  ⟨ch14_copy_vector_charge q d (ch14Blank ch5Output), ch15_record_erase_example.2.1,
    ch15_record_global_pure ch5Output ch5_output_weight⟩

/-- 対象の個別共役量も保存できる（装置の共役量は同じ d）。 -/
theorem ch15_copy_local_charge (q : Fin 2 → ℝ) (w : TemporalAmplitude (Fin 2 × Fin 2)) :
    ch5Expectation (fun z : Fin 2 × Fin 2 => q z.1) (ch14Copy w) =
      ch5Expectation (fun z : Fin 2 × Fin 2 => q z.1) w := by
  simpa only [add_zero] using ch14_copy_charge q 0 w

/-- 任意の対象・装置共役量スペクトル（装置内では縮退）で、
    同じ入力から何もしない操作と記録操作は異なる局所線形エントロピーを与える。
    q の固有値差の大きさに関する仮定はない。 -/
theorem ch15_gap_alone_insufficient (q : Fin 2 → Vec3) (d : Vec3) :
    (∀ Q : Vec3, ch5Expectation
      (ch13VectorSector (fun z : Fin 2 × Fin 2 => q z.1+d) Q)
      (ch14Copy (ch14Blank ch5Output)) = ch5Expectation
      (ch13VectorSector (fun z : Fin 2 × Fin 2 => q z.1+d) Q) (ch14Blank ch5Output)) ∧
    ch15LinearEntropy (ch15Reduced (ch14Blank ch5Output)) <
      ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Blank ch5Output))) := by
  constructor
  · intro Q
    exact ch14_copy_vector_sector q d Q (ch14Blank ch5Output)
  · rw [ch15_record_erase_example.1, ch15_record_erase_example.2.1]
    norm_num

/-! ## 15.5　共役量交換と時計条件付き位相
交換チャネルの局所縮約も混合化する。交換だけが原因ではない。
自由対角位相では非対角成分の大きさは変わらない。 -/

def ch15ExchangeJoint (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2 × Fin 2) :=
  fun z => ch5Embed u z.1 z.2

theorem ch15_exchange_reduced (u : TemporalAmplitude (Fin 2)) (i j : Fin 2) :
    ch15Reduced (ch15ExchangeJoint u) i j = if i = j then ch2Outer u i i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [ch15Reduced, ch15ExchangeJoint, ch5Embed, ch2Outer, Fin.sum_univ_two]

theorem ch15_exchange_entropy :
    ch15LinearEntropy (ch15Reduced (ch15ExchangeJoint ch5Output)) = 288/625 := by
  have he : ch15Reduced (ch15ExchangeJoint ch5Output) =
      ch15Reduced (ch14Copy (ch14Blank ch5Output)) := by
    funext i j
    rw [ch15_exchange_reduced, ch15_reduce_binary, ch14_record_dephase]
  rw [he]
  exact ch15_record_erase_example.2.1

theorem ch15_exchange_with_conservation (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (a : Fin 3) (hne : E a ≠ F a) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b p E F) ∧
    Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b p E F i) (fun _ => ch5Output) ∧
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Output ≠
      ch5Expectation (fun i => ch5ChargeA E F i a) ch5Input ∧
    ch15LinearEntropy (ch15Reduced (ch15ExchangeJoint ch5Output)) = 288/625 :=
  ⟨ch13_pair_shell_scattering b p E F, (ch5_pair_input_output_physical b p E F hE hF).2,
    ch5_pair_transfer_nonzero E F a hne, ch15_exchange_entropy⟩

theorem ch15_free_coherence_fixed {I : Type} (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) (i j : I) :
    ‖ch2Outer (ch6SystemAmplitude b e τ u) i j‖^2 = ‖ch2Outer u i j‖^2 := by
  rw [ch15_outer_entry_norm, ch15_outer_entry_norm, ch6_system_mode_weight, ch6_system_mode_weight]

theorem ch15_relational_coherence_fixed {I : Type} [Fintype I] (b : ModelParameters)
    (e k : I → ℝ) (Q τ : ℝ) (hc : Ch6Complementary e k Q)
    (u : TemporalAmplitude I) (i j : I) :
    ‖ch2Outer (ch6Conditional b k τ u) i j‖^2 = ‖ch2Outer u i j‖^2 := by
  rw [ch6_conditional_density b e k Q τ hc u]
  exact ch15_free_coherence_fixed b e τ u i j

/-! ## 15.6　時間の矢の物理的同定は未決
以下は公理ではない。記録の順序と時計の読み・熱力学的時間を区別する。
線形エントロピーに限った検査であり、増大から時計の存在は従わない。 -/

def Ch15RecordArrowGoal {S : Type} (physical : S → Prop) (advance : S → S)
    (clock entropy : S → ℝ) (recordCount : S → ℕ) : Prop :=
  (∃ s, physical s ∧ entropy s < entropy (advance s)) ∧
  ∀ s, physical s → physical (advance s) ∧ recordCount (advance s) = recordCount s+1 ∧
    clock s < clock (advance s) ∧ entropy s ≤ entropy (advance s)

/-- エネルギー差だけでなく、記録の重なりを物理模型から決める検査目標。 -/
def Ch15InteractionIdentificationGoal {S : Type} (physical : S → Prop)
    (u : S → TemporalAmplitude (Fin 2)) (overlapSq : S → ℝ) (actualEntropy : S → ℝ) : Prop :=
  (∃ s, physical s) ∧
  (∀ s, physical s → IsNormalized (u s) ∧ 0 ≤ overlapSq s ∧ overlapSq s ≤ 1 ∧
    actualEntropy s = 2*bornWeight (u s) 0*bornWeight (u s) 1*(1-overlapSq s))

/-! ## 15.7　限定的統合と監査 -/

theorem ch15_arrow_certificate :
    Ch5InnerPreserving ch14Copy ∧
    ch15LinearEntropy (ch15Reduced (ch14Blank ch5Output)) = 0 ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Blank ch5Output))) = 288/625 ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Copy (ch14Blank ch5Output)))) = 0 :=
  ⟨ch14_copy_inner, ch15_record_erase_example⟩

#print axioms ch15_reduced_factor
#print axioms ch15_overlap_bound
#print axioms ch15_joint_weight
#print axioms ch15_reduced_hermitian
#print axioms ch15_reduced_trace
#print axioms ch15_reduced_positive
#print axioms ch15_local_charge_fixed
#print axioms ch15_pure_purity
#print axioms ch15_joint_entropy_zero
#print axioms ch15_binary_entropy
#print axioms ch15_binary_entropy_nonneg
#print axioms ch15_binary_entropy_strict
#print axioms ch15_product_overlap
#print axioms ch15_product_record_normalized
#print axioms ch15_independent_record_entropy
#print axioms ch15_entropy_monotone
#print axioms ch15_record_erase_example
#print axioms ch15_record_charge_and_entropy
#print axioms ch15_copy_local_charge
#print axioms ch15_gap_alone_insufficient
#print axioms ch15_exchange_with_conservation
#print axioms ch15_relational_coherence_fixed
#print axioms ch15_arrow_certificate

end TemporalReconstruction
