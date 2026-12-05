module

public import PhaseSpace.Ch11_RelationalSchrodinger

/-!
# 第四部　量子力学の力学的再構成
# 第十二章　自由粒子・波束の広がり・古典極限
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイルは未確認。
第一〜第十一章を継承する。τ は第六章の時計条件付き読出しのラベル。

### 構成条件・証明範囲
L1. 自由発展は第六・十一章の対角生成子による条件付き振幅表示を用いる。
    異なる古典運動量の比較モードを同一古典ブロックの状態と同一視しない。
L2. 有限検出の例は第八章の干渉読出しと二位置較正候補を使用する。
    出力ラベルの広がりは実空間の波束の広がりとまだ同定しない。
L3. 有限量子振幅上で X+rP の平均・分散公式を導く。連続自由粒子で
    X(τ)=X+τP/m が成立するという物理的作用素対応は別条件である。
    有限次元で非零 CCR を仮定しない。連続非有界作用素の共通定義域、
    L² 波束の存在、自由発展による Heisenberg 恒等式は本章の未決仕様。
L4. 古典極限は平均位置の運動と確率集中を区別し、分散が小さいときの
    条件付き確率評価を行う。ℏ→0 や巨視的極限を無条件に主張しない。

新たな空間量子化・独立した古典時間を導入しない。
実行：lake build +PhaseSpace.Ch12_FreeWavepacket
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TemporalReconstruction

/-! ## 12.1　自由発展の対角統計と関係的時計 -/

def ch12ModeProbability {I : Type} (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) (i : I) : ℝ :=
  bornWeight (ch6SystemAmplitude b e τ u) i

theorem ch12_mode_probability_fixed {I : Type} (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) (i : I) :
    ch12ModeProbability b e τ u i = bornWeight u i :=
  ch6_system_mode_weight b e τ u i

theorem ch12_free_inner {I : Type} [Fintype I] (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) : Ch5InnerPreserving (ch6SystemAmplitude b e τ) := by
  intro u v
  unfold temporalInner
  apply Finset.sum_congr rfl
  intro i _
  let g := phase (τ*(-e i/b.hbar))
  have hg : g * star g = 1 := by
    rw [ch2_mul_star_self, show ‖g‖ = 1 from phase_norm _]
    norm_num
  change star (u i*g)*(v i*g) = star (u i)*v i
  rw [star_mul]
  calc
    _ = (g*star g)*(star (u i)*v i) := by ring
    _ = _ := by rw [hg, one_mul]

theorem ch12_free_inverse {I : Type} (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) :
    ch6SystemAmplitude b e (-τ) (ch6SystemAmplitude b e τ u) = u := by
  rw [← ch6_system_compose, neg_add_cancel, ch6_system_zero]

theorem ch12_diagonal_mean_fixed {I : Type} [Fintype I] (b : ModelParameters)
    (e q : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch8Mean (ch12ModeProbability b e τ u) q = ch8Mean (bornWeight u) q := by
  unfold ch8Mean
  simp_rw [ch12_mode_probability_fixed]

theorem ch12_diagonal_variance_fixed {I : Type} [Fintype I] (b : ModelParameters)
    (e q : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch8Variance (ch12ModeProbability b e τ u) q = ch8Variance (bornWeight u) q := by
  unfold ch8Variance
  rw [ch12_diagonal_mean_fixed]
  simp_rw [ch12_mode_probability_fixed]

/-- p_i は比較運動量スペクトル。同定されれば各成分の平均・分散が保存される。 -/
theorem ch12_momentum_moments_fixed {I : Type} [Fintype I] (b : ModelParameters)
    (M τ : ℝ) (p : I → Vec3) (u : TemporalAmplitude I) (a : Fin 3) :
    ch8Mean (ch12ModeProbability b (ch11NRSpectrum b M p) τ u) (fun i => p i a) =
      ch8Mean (bornWeight u) (fun i => p i a) ∧
    ch8Variance (ch12ModeProbability b (ch11NRSpectrum b M p) τ u) (fun i => p i a) =
      ch8Variance (bornWeight u) (fun i => p i a) :=
  ⟨ch12_diagonal_mean_fixed b _ _ τ u, ch12_diagonal_variance_fixed b _ _ τ u⟩

theorem ch12_free_energy_fixed {I : Type} [Fintype I] (b : ModelParameters)
    (e : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch5Expectation e (ch6SystemAmplitude b e τ u) = ch5Expectation e u :=
  ch11_diagonal_expectation_preserved b e e τ u

/-- 時計条件付き密度行列と自由比較発展は同じ検出確率を与える。 -/
theorem ch12_relational_detector {I : Type} [Fintype I] (b : ModelParameters)
    (e k : I → ℝ) (Q τ : ℝ) (hc : Ch6Complementary e k Q)
    (u v : TemporalAmplitude I) :
    ch8EffectWeight (ch2Outer (ch6Conditional b k τ u)) v =
      ch8EffectWeight (ch2Outer (ch6SystemAmplitude b e τ u)) v := by
  rw [ch6_conditional_density b e k Q τ hc]

/-! ## 12.2　非相対論的近似の振幅誤差
固有値の誤差だけでなく、時計ラベル τ の条件付き状態の ℓ² 誤差を評価する。
有限時間側の同一モード表現内の評価。 -/

theorem ch12_phase_difference_sq (x y : ℝ) :
    ‖phase x-phase y‖^2 = 2-2*Real.cos (x-y) := by
  have h : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [h, norm_mul, phase_norm, mul_one]
  have he : phase (x-y)-1 = -(1-phase (x-y)) := by ring
  rw [he, norm_neg, ch4_phase_distance_sq]

/-- 単位円上の弦長の二乗は角度差の二乗以下。 -/
theorem ch12_phase_difference_bound (x y : ℝ) :
    ‖phase x-phase y‖^2 ≤ (x-y)^2 := by
  rw [ch12_phase_difference_sq]
  have hc := Real.cos_two_mul ((x-y)/2)
  rw [show 2*((x-y)/2) = x-y by ring] at hc
  have hsc := Real.sin_sq_add_cos_sq ((x-y)/2)
  have hs := Real.sin_sq_le_sq (x := (x-y)/2)
  nlinarith

theorem ch12_mode_error_bound {I : Type} (b : ModelParameters) (e f : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) (i : I) :
    ‖ch6SystemAmplitude b e τ u i-ch6SystemAmplitude b f τ u i‖^2 ≤
      bornWeight u i * (τ*(e i-f i)/b.hbar)^2 := by
  unfold ch6SystemAmplitude bornWeight
  rw [← mul_sub, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := ch12_phase_difference_bound (τ*(-e i/b.hbar)) (τ*(-f i/b.hbar))
  have he : τ*(-e i/b.hbar)-τ*(-f i/b.hbar) = -(τ*(e i-f i)/b.hbar) := by ring
  rw [he, neg_sq] at h
  exact h

/-- 近似発展と厳密発展の距離。関数型の sup ノルムでなく totalWeight を使う。 -/
theorem ch12_evolution_error_bound {I : Type} [Fintype I] (b : ModelParameters)
    (e f : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    totalWeight (ch6SystemAmplitude b e τ u-ch6SystemAmplitude b f τ u) ≤
      τ^2/b.hbar^2 * ∑ i, bornWeight u i*(e i-f i)^2 := by
  unfold totalWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖ch6SystemAmplitude b e τ u i-ch6SystemAmplitude b f τ u i‖^2 ≤ _
  calc
    _ ≤ bornWeight u i*(τ*(e i-f i)/b.hbar)^2 := ch12_mode_error_bound b e f τ u i
    _ = _ := by ring

/-- 第十一章のエネルギー誤差をそのまま時間条件付き振幅の誤差へ伝播させる。 -/
theorem ch12_nr_evolution_error {I : Type} [Fintype I] (b : ModelParameters)
    (M : ℝ) (hM : 0 < M) (p : I → Vec3) (τ : ℝ) (u : TemporalAmplitude I) :
    totalWeight (ch6SystemAmplitude b (ch11NRSpectrum b M p) τ u -
      ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) τ u) ≤
      τ^2/b.hbar^2 * ∑ i, bornWeight u i*((ch11SpatialTerm b (p i))^2/(8*M^3))^2 := by
  apply le_trans (ch12_evolution_error_bound b _ _ τ u)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (bornWeight_nonneg u i)
  have h := ch11_free_error b M (p i) hM
  exact pow_le_pow_left₀ h.1 h.2 2

/-! ## 12.3　二モード波束の候補：局在・広がり・再局在
モードの対角確率は固定。検出基底での分布が相対位相により変化する。
位置の割当て 0,L は比較較正であって実位置の同定ではない。 -/

def ch12Balanced : TemporalAmplitude (Fin 2) :=
  fun _ => (ch6ClockScale (Fin 2) : ℂ)

theorem ch12_balanced_weight : IsNormalized ch12Balanced := by
  change totalWeight ch12Balanced = 1
  unfold totalWeight bornWeight ch12Balanced
  rw [Fin.sum_univ_two]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ch6_clockScale_pos (Fin 2))]
  linarith [ch6_binary_scale]

theorem ch12_balanced_outer (i j : Fin 2) :
    ch2Outer ch12Balanced i j = ((1/2 : ℝ) : ℂ) := by
  let r := ch6ClockScale (Fin 2)
  have hr : star (r : ℂ) = (r : ℂ) := by simp
  have hs : r^2 = (1/2 : ℝ) := by
    dsimp [r]
    linarith [ch6_binary_scale]
  change (r : ℂ)*star (r : ℂ) = _
  rw [hr, ← pow_two, ← Complex.ofReal_pow, hs]

def ch12Port (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) (r : Fin 2) : ℝ :=
  ch8PortWeight (ch2Outer (ch6SystemAmplitude b e τ ch12Balanced)) r

def ch12BeatAngle (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) : ℝ :=
  (e 1-e 0)*τ/b.hbar

theorem ch12_balanced_diagonal (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) :
    ch8DiagonalPart (ch2Outer (ch6SystemAmplitude b e τ ch12Balanced)) = 1 := by
  unfold ch8DiagonalPart
  rw [ch6_system_outer_entry, ch6_system_outer_entry]
  simp [ch12_balanced_outer, phase] <;> norm_num

theorem ch12_balanced_interference (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) :
    ch8InterferencePart (ch2Outer (ch6SystemAmplitude b e τ ch12Balanced)) =
      Real.cos (ch12BeatAngle b e τ) := by
  unfold ch8InterferencePart ch12BeatAngle
  rw [ch6_system_outer_entry, ch6_system_outer_entry, ch12_balanced_outer, ch12_balanced_outer]
  rw [show (e 0-e 1)*τ/b.hbar = -((e 1-e 0)*τ/b.hbar) by ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ch4_phase_re, Real.cos_neg]
  ring

theorem ch12_port_formula (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) :
    ch12Port b e τ 0 = (1+Real.cos (ch12BeatAngle b e τ))/2 ∧
    ch12Port b e τ 1 = (1-Real.cos (ch12BeatAngle b e τ))/2 := by
  unfold ch12Port
  constructor
  · rw [ch8_port_zero, ch12_balanced_diagonal, ch12_balanced_interference]
  · rw [ch8_port_one, ch12_balanced_diagonal, ch12_balanced_interference]

theorem ch12_port_nonneg (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) (r : Fin 2) :
    0 ≤ ch12Port b e τ r := ch8_port_nonneg _ (ch2_outer_positive _) r

theorem ch12_port_sum (b : ModelParameters) (e : Fin 2 → ℝ) (τ : ℝ) :
    ch12Port b e τ 0+ch12Port b e τ 1 = 1 := by
  rw [(ch12_port_formula b e τ).1, (ch12_port_formula b e τ).2]
  ring

theorem ch12_port_variance (b : ModelParameters) (e : Fin 2 → ℝ) (τ L : ℝ) :
    ch8Variance (ch12Port b e τ) (ch8LinePosition L) =
      (Real.sin (ch12BeatAngle b e τ))^2*L^2/4 := by
  rw [ch8_two_position_variance _ _ (ch12_port_sum b e τ),
    (ch12_port_formula b e τ).1, (ch12_port_formula b e τ).2]
  have h := Real.sin_sq_add_cos_sq (ch12BeatAngle b e τ)
  calc
    _ = (1-(Real.cos (ch12BeatAngle b e τ))^2)*L^2/4 := by ring
    _ = _ := by rw [show 1-(Real.cos (ch12BeatAngle b e τ))^2 =
        (Real.sin (ch12BeatAngle b e τ))^2 by linarith]

theorem ch12_initial_localized (b : ModelParameters) (e : Fin 2 → ℝ) (L : ℝ) :
    ch12Port b e 0 0 = 1 ∧ ch12Port b e 0 1 = 0 ∧
      ch8Variance (ch12Port b e 0) (ch8LinePosition L) = 0 := by
  rw [(ch12_port_formula b e 0).1, (ch12_port_formula b e 0).2, ch12_port_variance]
  norm_num [ch12BeatAngle]

/-- 正のスペクトル差がある場合、正の時計読出しで分散 L²/4 が現れる。 -/
theorem ch12_spread_quarter (b : ModelParameters) (e : Fin 2 → ℝ)
    (he : e 0 < e 1) (L : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ch12Port b e τ 0 = 1/2 ∧ ch12Port b e τ 1 = 1/2 ∧
      ch8Variance (ch12Port b e τ) (ch8LinePosition L) = L^2/4 := by
  let τ := Real.pi*b.hbar/(2*(e 1-e 0))
  have hg : 0 < e 1-e 0 := sub_pos.mpr he
  have ht : 0 < τ := div_pos (mul_pos Real.pi_pos b.hbar_pos) (by positivity)
  have hθ : ch12BeatAngle b e τ = Real.pi/2 := by
    unfold ch12BeatAngle
    dsimp [τ]
    field_simp [ne_of_gt hg, ne_of_gt b.hbar_pos] <;> ring
  refine ⟨τ, ht, ?_⟩
  rw [(ch12_port_formula b e τ).1, (ch12_port_formula b e τ).2, ch12_port_variance, hθ]
  norm_num

theorem ch12_relocalized (b : ModelParameters) (e : Fin 2 → ℝ)
    (he : e 0 < e 1) (L : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ch12Port b e τ 0 = 0 ∧ ch12Port b e τ 1 = 1 ∧
      ch8Variance (ch12Port b e τ) (ch8LinePosition L) = 0 := by
  let τ := Real.pi*b.hbar/(e 1-e 0)
  have hg : 0 < e 1-e 0 := sub_pos.mpr he
  have ht : 0 < τ := div_pos (mul_pos Real.pi_pos b.hbar_pos) hg
  have hθ : ch12BeatAngle b e τ = Real.pi := by
    unfold ch12BeatAngle
    dsimp [τ]
    field_simp [ne_of_gt hg, ne_of_gt b.hbar_pos] <;> ring
  refine ⟨τ, ht, ?_⟩
  rw [(ch12_port_formula b e τ).1, (ch12_port_formula b e τ).2, ch12_port_variance, hθ]
  norm_num

/-- エネルギー差がないとこの自由発展では検出分布は変化しない。 -/
theorem ch12_degenerate_no_spread (b : ModelParameters) (e : Fin 2 → ℝ)
    (he : e 0 = e 1) (τ L : ℝ) :
    ch8Variance (ch12Port b e τ) (ch8LinePosition L) = 0 := by
  rw [ch12_port_variance]
  simp [ch12BeatAngle, he]

/-- 同じ確率変化は固定全保存量の相関状態から条件付きに取り出せる。 -/
theorem ch12_relational_ports (b : ModelParameters) (e k : Fin 2 → ℝ)
    (Q τ : ℝ) (hc : Ch6Complementary e k Q) (r : Fin 2) :
    ch8PortWeight (ch2Outer (ch6Conditional b k τ ch12Balanced)) r = ch12Port b e τ r := by
  rw [ch6_conditional_density b e k Q τ hc]
  rfl

/-- 第十一章の NR 生成子でも、全モードで古典運動量が同じならこの広がりは生じない。 -/
theorem ch12_nr_equal_momentum_no_spread (b : ModelParameters) (M : ℝ)
    (p : Fin 2 → Vec3) (hp : p 0 = p 1) (τ L : ℝ) :
    ch8Variance (ch12Port b (ch11NRSpectrum b M p) τ) (ch8LinePosition L) = 0 := by
  apply ch12_degenerate_no_spread
  unfold ch11NRSpectrum
  rw [hp]

/-- 異なる比較運動量ラベルで非零の自由エネルギー差を構成する。
    異なる古典ブロックのコヒーレンスを無条件には導入しない。 -/
def ch12ExampleMomenta : Fin 2 → Vec3 := fun i => if i = 0 then 0 else axis 0

theorem ch12_nr_gap_example (b : ModelParameters) (M : ℝ) (hM : 0 < M) :
    ch11NRSpectrum b M ch12ExampleMomenta 0 < ch11NRSpectrum b M ch12ExampleMomenta 1 := by
  have h0 : ch11NRSpectrum b M ch12ExampleMomenta 0 = 0 := by
    norm_num [ch11NRSpectrum, ch11FreeKinetic, ch11ApproxKinetic, ch11SpatialTerm,
      ch12ExampleMomenta, normSquared, dot3]
  have h1 : ch11NRSpectrum b M ch12ExampleMomenta 1 = b.lightSpeed^2/(2*M) := by
    norm_num [ch11NRSpectrum, ch11FreeKinetic, ch11ApproxKinetic, ch11SpatialTerm,
      ch12ExampleMomenta, normSquared, dot3, axis]
  rw [h0, h1]
  exact div_pos (sq_pos_of_ne_zero (ne_of_gt b.lightSpeed_pos)) (by positivity)

theorem ch12_nr_spread_example (b : ModelParameters) (M : ℝ) (hM : 0 < M) (L : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧
      ch8Variance (ch12Port b (ch11NRSpectrum b M ch12ExampleMomenta) τ)
        (ch8LinePosition L) = L^2/4 := by
  obtain ⟨τ, ht, _, _, hv⟩ := ch12_spread_quarter b _ (ch12_nr_gap_example b M hM) L
  exact ⟨τ, ht, hv⟩

/-! ## 12.4　自由波束の有限比較：固有モードの線形合成
第十一章で証明済みの各格子固有モードを合成する。
基底の完全性や物理的な位置較正はここでは仮定しない。 -/

def ch12GridPacket (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (c : TemporalAmplitude (Fin (n+1))) (τ : ℝ) : TemporalAmplitude (Fin (n+1)) :=
  fun l => ∑ j, c j*ch11GridWave b m a n j τ l

theorem ch12_grid_packet_zero (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (c : TemporalAmplitude (Fin (n+1))) (l : Fin (n+1)) :
    ch12GridPacket b m a n c 0 l = ∑ j, c j*ch4FourierMode n j l := by
  unfold ch12GridPacket ch11GridWave
  simp_rw [ch6_system_zero]

theorem ch12_grid_packet_deriv (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (c : TemporalAmplitude (Fin (n+1))) (τ : ℝ) (l : Fin (n+1)) :
    HasDerivAt (fun t => ch12GridPacket b m a n c t l)
      (∑ j, c j*deriv (fun t => ch11GridWave b m a n j t l) τ) τ := by
  unfold ch12GridPacket
  apply ch11_finite_sum_deriv
  intro j _
  have hd := ch6_system_deriv b (fun _ : Fin (n+1) => ch11GridSpectrum b m a n j)
    (ch4FourierMode n j) l τ
  change HasDerivAt (fun t => ch11GridWave b m a n j t l) _ τ at hd
  rw [hd.deriv]
  convert hd.const_mul (c j) using 1 <;> first | rfl | (funext t; rfl) | ring

theorem ch12_grid_packet_laplacian (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (c : TemporalAmplitude (Fin (n+1))) (τ : ℝ) (l : Fin (n+1)) :
    ch4Laplacian a (ch12GridPacket b m a n c τ) l =
      ∑ j, c j*ch4Laplacian a (ch11GridWave b m a n j τ) l := by
  unfold ch4Laplacian ch4Shift ch4BackShift ch12GridPacket
  calc
    _ = (∑ j, (2*(c j*ch11GridWave b m a n j τ l) -
      c j*ch11GridWave b m a n j τ ((finRotate (n+1)) l) -
      c j*ch11GridWave b m a n j τ ((finRotate (n+1)).symm l))) / ((a : ℂ)^2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem ch12_grid_packet_schrodinger (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (c : TemporalAmplitude (Fin (n+1))) (τ : ℝ) (l : Fin (n+1)) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t => ch12GridPacket b m a n c t l) τ =
      ((b.hbar^2/(2*m) : ℝ) : ℂ)*ch4Laplacian a (ch12GridPacket b m a n c τ) l := by
  rw [(ch12_grid_packet_deriv b m a n c τ l).deriv, ch12_grid_packet_laplacian,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = c j*(Complex.I*(b.hbar : ℂ)*deriv (fun t => ch11GridWave b m a n j t l) τ) := by ring
    _ = _ := by rw [ch11_grid_schrodinger]; ring

/-! ## 12.5　群速度の比較：二次分散関係からの導出
一次元の波数 k で E=ℏ²k²/(2m)。波束の群速度は (∂E/∂k)/ℏ。
この数式が実際の位置の移動を表すかは別の物理同定を必要とする。 -/

def ch12Dispersion1 (b : ModelParameters) (m k : ℝ) : ℝ := b.hbar^2*k^2/(2*m)

theorem ch12_dispersion_deriv (b : ModelParameters) (m k : ℝ) (hm : 0 < m) :
    HasDerivAt (ch12Dispersion1 b m) (b.hbar^2*k/m) k := by
  have hd := ((hasDerivAt_id k).pow 2).const_mul (b.hbar^2/(2*m))
  have hfun : (fun t : ℝ => (b.hbar^2/(2*m)) * t^2) = ch12Dispersion1 b m := by
    funext t
    unfold ch12Dispersion1
    ring
  have h : HasDerivAt (fun t : ℝ => (b.hbar^2/(2*m))*t^2)
      ((b.hbar^2/(2*m))*(2*k)) k := by
    convert hd using 1 <;> first | rfl | (funext t; rfl) | (norm_num <;> ring)
  rw [hfun] at h
  have he : (b.hbar^2/(2*m))*(2*k) = b.hbar^2*k/m := by
    field_simp [ne_of_gt hm] <;> ring
  rwa [he] at h

theorem ch12_group_velocity (b : ModelParameters) (m k : ℝ) (hm : 0 < m) :
    deriv (ch12Dispersion1 b m) k/b.hbar = b.hbar*k/m := by
  rw [(ch12_dispersion_deriv b m k hm).deriv]
  field_simp [ne_of_gt hm, ne_of_gt b.hbar_pos] <;> ring

/-! ## 12.6　期待値と分散の自由運動公式
有限内積空間における X+rP の恒等式。自由 Heisenberg 発展そのものの
同定は未証明である。r=τ/m と同定された場合にのみ自由粒子へ適用する。 -/

def ch12AffineAction {I : Type} (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (r : ℝ) : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I := A+(r : ℂ) • B

theorem ch12_affine_action_apply {I : Type}
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (r : ℝ)
    (u : TemporalAmplitude I) (i : I) :
    ch12AffineAction A B r u i = A u i+(r : ℂ)*B u i := by
  simp [ch12AffineAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem ch12_affine_mean {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (r : ℝ) (u : TemporalAmplitude I) :
    ch10Mean (ch12AffineAction A B r) u = ch10Mean A u+r*ch10Mean B u := by
  have h : temporalInner u (ch12AffineAction A B r u) =
      temporalInner u (A u)+(r : ℂ)*temporalInner u (B u) := by
    unfold temporalInner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ch12_affine_action_apply]
    ring
  unfold ch10Mean
  rw [h, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem ch12_affine_centered {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (r : ℝ) (u : TemporalAmplitude I) (i : I) :
    ch10Centered (ch12AffineAction A B r) u i =
      ch10Centered A u i+(r : ℂ)*ch10Centered B u i := by
  unfold ch10Centered
  rw [ch12_affine_mean, ch12_affine_action_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- 実共分散。第十章の中心化内積の実部に相当する有限和。 -/
def ch12Covariance {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (u : TemporalAmplitude I) : ℝ :=
  ∑ i, (
    (ch10Centered A u i).re * (ch10Centered B u i).re +
    (ch10Centered A u i).im * (ch10Centered B u i).im
  )

theorem ch12_complex_norm_affine (x y : ℂ) (r : ℝ) :
    ‖x+(r : ℂ)*y‖^2 = ‖x‖^2+2*r*(x.re*y.re+x.im*y.im)+r^2*‖y‖^2 := by
  simp only [ch10_complex_norm_parts, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem ch12_affine_variance {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (r : ℝ) (u : TemporalAmplitude I) :
    ch10Variance (ch12AffineAction A B r) u = ch10Variance A u+
      2*r*ch12Covariance A B u+r^2*ch10Variance B u := by
  unfold ch10Variance totalWeight bornWeight ch12Covariance
  simp_rw [ch12_affine_centered, ch12_complex_norm_affine]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- X(τ)=X+τP/m が成り立つ候補表現での平均・分散の公式。 -/
theorem ch12_ballistic_moments {I : Type} [Fintype I]
    (X P : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (m τ : ℝ)
    (u : TemporalAmplitude I) :
    ch10Mean (ch12AffineAction X P (τ/m)) u = ch10Mean X u+τ/m*ch10Mean P u ∧
    ch10Variance (ch12AffineAction X P (τ/m)) u = ch10Variance X u+
      2*(τ/m)*ch12Covariance X P u+(τ/m)^2*ch10Variance P u :=
  ⟨ch12_affine_mean X P _ u, ch12_affine_variance X P _ u⟩

/-- 初期共分散零、非零運動量分散なら、自由運動公式の下で分散が増える。 -/
theorem ch12_ballistic_spread {I : Type} [Fintype I]
    (X P : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (m τ : ℝ)
    (hm : m ≠ 0) (ht : τ ≠ 0) (u : TemporalAmplitude I)
    (hc : ch12Covariance X P u = 0) (hp : 0 < ch10Variance P u) :
    ch10Variance X u < ch10Variance (ch12AffineAction X P (τ/m)) u := by
  rw [ch12_affine_variance, hc, mul_zero, add_zero]
  have h := mul_pos (sq_pos_of_ne_zero (div_ne_zero ht hm)) hp
  linarith

/-! ## 12.7　古典極限の確率的条件
期待値の古典的運動だけでは局在は従わない。
任意の有限観測分布に対し Chebyshev 型評価を行う。 -/

def ch12Tail {I : Type} [Fintype I] (w x : I → ℝ) (center ε : ℝ) : ℝ := by
  classical
  exact ∑ i, if ε ≤ |x i-center| then w i else 0

theorem ch12_tail_nonneg {I : Type} [Fintype I] (w x : I → ℝ) (center ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ ch12Tail w x center ε := by
  classical
  unfold ch12Tail
  apply Finset.sum_nonneg
  intro i _
  by_cases h : ε ≤ |x i-center| <;> simp [h, hw i]

theorem ch12_tail_bound {I : Type} [Fintype I]
    (w x : I → ℝ) (ε : ℝ)
    (he : 0 < ε) (hw : ∀ i, 0 ≤ w i) :
    ch12Tail w x (ch8Mean w x) ε ≤
      ch8Variance w x / ε^2 := by
  classical
  unfold ch12Tail ch8Variance
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : ε ≤ |x i-ch8Mean w x|
  · rw [if_pos h]
    apply (le_div_iff₀
      (sq_pos_of_ne_zero (ne_of_gt he))).mpr
    have hs := pow_le_pow_left₀ he.le h 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_left hs (hw i)
  · rw [if_neg h]
    exact div_nonneg
      (mul_nonneg (hw i) (sq_nonneg _))
      (sq_nonneg _)

/-- 分散 ≤ δ ε² なら平均から ε 以上離れる確率は δ 以下。 -/
theorem ch12_concentration {I : Type} [Fintype I] (w x : I → ℝ) (ε δ : ℝ)
    (he : 0 < ε) (hw : ∀ i, 0 ≤ w i) (hv : ch8Variance w x ≤ δ*ε^2) :
    ch12Tail w x (ch8Mean w x) ε ≤ δ := by
  apply le_trans (ch12_tail_bound w x ε he hw)
  exact (div_le_iff₀ (sq_pos_of_ne_zero (ne_of_gt he))).mpr hv

/-! ## 12.8　未決仕様と限定的統合
実際の位置・運動量分布を同定し、同一物理状態・同一時計で自由方程式と
自由位置の平均・分散を同時に再現する必要がある。 -/

/-- 物理的な自由発展の観測仕様。実位置の較正と作用素の同定は別途必要。
    これは証明した定理でなく、候補物理模型に課す検査目標。 -/
def Ch12FreeMomentGoal {S : Type} (physical : S → Prop) (read : S → ℝ)
    (advance : ℝ → S → S) (mass : ℝ)
    (meanX meanP varX varP covXP : S → ℝ) : Prop :=
  0 < mass ∧ (∃ s, physical s) ∧
  ∀ s τ, physical s → physical (advance τ s) ∧
    read (advance τ s) = read s+τ ∧
    meanP (advance τ s) = meanP s ∧ varP (advance τ s) = varP s ∧
    meanX (advance τ s) = meanX s+τ/mass*meanP s ∧
    varX (advance τ s) = varX s+2*(τ/mass)*covXP s+(τ/mass)^2*varP s

/-- 同じ有限二モードの条件付き時計読出しに対する非自明な広がり。
    実空間波束の再構成、連続極限の保証ではない。 -/
theorem ch12_packet_certificate (b : ModelParameters) (e k : Fin 2 → ℝ)
    (Q L : ℝ) (hc : Ch6Complementary e k Q) (he : e 0 < e 1) (hL : L ≠ 0) :
    IsNormalized ch12Balanced ∧
    (∀ τ r, ch8PortWeight (ch2Outer (ch6Conditional b k τ ch12Balanced)) r =
      ch12Port b e τ r) ∧
    ch8Variance (ch12Port b e 0) (ch8LinePosition L) = 0 ∧
    ∃ τ : ℝ, 0 < τ ∧ 0 < ch8Variance (ch12Port b e τ) (ch8LinePosition L) := by
  refine ⟨ch12_balanced_weight, fun τ r => ch12_relational_ports b e k Q τ hc r,
    (ch12_initial_localized b e L).2.2, ?_⟩
  obtain ⟨τ, ht, _, _, hv⟩ := ch12_spread_quarter b e he L
  refine ⟨τ, ht, ?_⟩
  rw [hv]
  exact div_pos (sq_pos_of_ne_zero hL) (by norm_num)

/-! ## 12.9　公理依存監査
以下はコンパイル時の検査命令であって実行結果ではない。 -/

#print axioms ch12_free_inner
#print axioms ch12_free_inverse
#print axioms ch12_momentum_moments_fixed
#print axioms ch12_free_energy_fixed
#print axioms ch12_relational_detector
#print axioms ch12_phase_difference_sq
#print axioms ch12_phase_difference_bound
#print axioms ch12_mode_error_bound
#print axioms ch12_evolution_error_bound
#print axioms ch12_nr_evolution_error
#print axioms ch12_balanced_weight
#print axioms ch12_balanced_outer
#print axioms ch12_port_formula
#print axioms ch12_port_nonneg
#print axioms ch12_port_variance
#print axioms ch12_initial_localized
#print axioms ch12_spread_quarter
#print axioms ch12_relocalized
#print axioms ch12_degenerate_no_spread
#print axioms ch12_relational_ports
#print axioms ch12_nr_equal_momentum_no_spread
#print axioms ch12_nr_gap_example
#print axioms ch12_nr_spread_example
#print axioms ch12_grid_packet_deriv
#print axioms ch12_grid_packet_laplacian
#print axioms ch12_grid_packet_schrodinger
#print axioms ch12_dispersion_deriv
#print axioms ch12_group_velocity
#print axioms ch12_affine_mean
#print axioms ch12_affine_variance
#print axioms ch12_ballistic_moments
#print axioms ch12_ballistic_spread
#print axioms ch12_tail_bound
#print axioms ch12_concentration
#print axioms ch12_packet_certificate

end TemporalReconstruction
