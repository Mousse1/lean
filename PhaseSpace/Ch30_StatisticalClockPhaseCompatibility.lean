module

public import PhaseSpace.Ch29_StableStatisticalClock

/-!
# 第三十章　三次元時間・共変POVM・次元障害

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
実行：lake build +PhaseSpace.Ch30_StatisticalClockPhaseCompatibility

Ch20 の厳密な固定時計の障害と、Ch26〜29 の統計的な進行を区別する。
1. 三次元、共通線形変位、同一自由質量殻、方向分離、全モードの
   正の射影進行率を、四モードで同時に構成する。
2. 同じ四モード上に二結果の有限 POVM を構成する。時計方向の半周期
   並進は二結果を交換する。周期的時計であり、大域的な実数時計ではない。
3. 全状態・全空間変位に対する時計統計の厳密な不変性は、同じ並進で
   読みが変わる非自明な時計とは両立しない。全射性を明示して証明する。
4. 近似固定の上限と、時計の識別能が与える下限を示す。雑音を増やす
   だけでは時計の性能も低下する。限定された変位集合上での両立と、
   全変位にわたる一様な近似固定を区別する。

注意：正の自由流の射影進行率は、POVM の結果が各履歴で単調になる
ことを意味しない。流パラメータの向き、時計軸、位相・質量殻の模型、
読出し効果は構成の入力である。時間座標の並進と制約流全体の作用は
異なる。F と Ch23 の状態写像 W を同定しない。四モード模型は通常の
三次元連続位置表示の完全な再構成ではない。保存的散乱による実時計
の運用、時計の精度・周期計数、実験的較正はなお必要である。

既存章を変更しない。末尾の #print axioms はローカル監査用。
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 30.1　三次元における四モードの共通位相対応 -/

/-- 正の半球上のアフィン独立な四点。長さはすべて 5r (r>0)。 -/
def ch30Energy (r : ℝ) (i : Fin 4) : Vec3 :=
  if i = 0 then vec3 0 0 (5*r)
  else if i = 1 then vec3 (3*r) 0 (4*r)
  else if i = 2 then vec3 0 (3*r) (4*r)
  else vec3 (-3*r) 0 (4*r)

def ch30Momentum (κ r : ℝ) (i : Fin 4) : Vec3 := (-κ) • ch30Energy r i

def ch30Lift (κ : ℝ) : Vec3 →ₗ[ℝ] Vec3 := κ • (LinearMap.id : Vec3 →ₗ[ℝ] Vec3)

def ch30Point (κ r : ℝ) (i : Fin 4) : PhasePoint :=
  ((0,0),(ch30Momentum κ r i,-ch30Energy r i))

theorem ch30_lift_apply (κ : ℝ) (dx : Vec3) : ch30Lift κ dx = κ • dx := by
  simp [ch30Lift]

theorem ch30_energy_point (κ r : ℝ) (i : Fin 4) :
    temporalEnergy (ch30Point κ r i) = ch30Energy r i := by
  change -(-ch30Energy r i) = ch30Energy r i
  exact neg_neg _

theorem ch30_energy_square (r : ℝ) (i : Fin 4) :
    normSquared (ch30Energy r i) = 25*r^2 := by
  fin_cases i <;> norm_num [normSquared, dot3, ch30Energy, vec3, Fin.sum_univ_succ] <;> ring

theorem ch30_momentum_square (κ r : ℝ) (i : Fin 4) :
    normSquared (ch30Momentum κ r i) = 25*κ^2*r^2 := by
  fin_cases i <;> norm_num [normSquared, dot3, ch30Momentum, ch30Energy, vec3,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ] <;> ring

/-- Ch20 の単一モードの実数位相対応も、全モードに共通の写像で満たす。 -/
theorem ch30_phase_transfer (κ r : ℝ) (i : Fin 4) :
    PhaseTransferGoal (ch30Momentum κ r i) (ch30Energy r i) (ch30Lift κ) := by
  intro dx
  rw [ch30_lift_apply, ch30Momentum, dot3_smul_left, dot3_smul_right]
  ring

theorem ch30_relative_transfer (κ r : ℝ) (i j : Fin 4) (dx : Vec3) :
    -dot3 (ch30Energy r i-ch30Energy r j) (ch30Lift κ dx) =
      dot3 (ch30Momentum κ r i-ch30Momentum κ r j) dx := by
  rw [ch30_lift_apply]
  simp [ch30Momentum, dot3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_succ] <;> ring

theorem ch30_horizontal_relative (b : ModelParameters) (κ r : ℝ) (i : Fin 4) (dx : Vec3) :
    ch20RelativeConnection b (ch30Momentum κ r i) (ch30Energy r i) dx (ch30Lift κ dx) 0 = 0 :=
  (ch20_relative_horizontal_iff b _ _ _ _).mpr (ch30_phase_transfer κ r i dx)

/-- 運動量差が三方向を分離する。位相の 2π 周期を取る前の実数線形条件。 -/
theorem ch30_separation (κ r : ℝ) (hκ : κ ≠ 0) (hr : r ≠ 0) (dx : Vec3)
    (h : ∀ i j : Fin 4, dot3 (ch30Momentum κ r i-ch30Momentum κ r j) dx = 0) : dx = 0 := by
  have h1 := h 1 0
  have h2 := h 2 0
  have h3 := h 3 0
  norm_num [ch30Momentum, ch30Energy, vec3, dot3, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_succ] at h1 h2 h3
  have hx : (κ*r)*dx 0 = 0 := by nlinarith only [h1,h3]
  have hz : (κ*r)*dx 2 = 0 := by nlinarith only [h1,h3]
  have hy : (κ*r)*dx 1 = 0 := by nlinarith only [h2,hz]
  have hkr : κ*r ≠ 0 := mul_ne_zero hκ hr
  funext a
  fin_cases a
  · exact (mul_eq_zero.mp hx).resolve_left hkr
  · exact (mul_eq_zero.mp hy).resolve_left hkr
  · exact (mul_eq_zero.mp hz).resolve_left hkr

theorem ch30_separates (κ r : ℝ) (hκ : κ ≠ 0) (hr : r ≠ 0) :
    Ch17Separates (ch30Momentum κ r) := by
  intro dx h
  exact ch30_separation κ r hκ hr dx h

/-! ## 30.2　共通質量殻と時計の正の進行率 -/

/-- κ を選んだ上で r を較正すれば、四点は同じ自由質量殻に乗る。 -/
theorem ch30_common_shell (b : ModelParameters) (κ r : ℝ)
    (h : 25*r^2*(1-b.lightSpeed^2*κ^2) = b.massParameter^2) (i : Fin 4) :
    phasePointOnShell b (ch30Point κ r i) := by
  apply (freeMassShell_iff b (ch30Point κ r i).2.1 (temporalEnergy (ch30Point κ r i))).mpr
  rw [ch30_energy_point]
  have he : normSquared (ch30Energy r i) = b.lightSpeed^2*normSquared (ch30Momentum κ r i)+b.massParameter^2 := by
    rw [ch30_energy_square, ch30_momentum_square]
    nlinarith only [h]
  first | exact he | exact he.symm | simpa [ch30Point] using he | simpa [ch30Point] using he.symm

/-- 任意の正の質量について、c²κ²<1 なら正の r を構成できる。 -/
theorem ch30_radius_exists (b : ModelParameters) (κ : ℝ)
    (hm : 0 < b.massParameter) (hk : b.lightSpeed^2*κ^2 < 1) :
    ∃ r : ℝ, 0 < r ∧ 25*r^2*(1-b.lightSpeed^2*κ^2) = b.massParameter^2 := by
  let D : ℝ := 25*(1-b.lightSpeed^2*κ^2)
  have hD : 0 < D := mul_pos (by norm_num : (0 : ℝ) < 25) (sub_pos.mpr hk)
  have hx : 0 < b.massParameter^2/D := div_pos (pow_pos hm 2) hD
  refine ⟨Real.sqrt (b.massParameter^2/D), Real.sqrt_pos.2 hx, ?_⟩
  rw [Real.sq_sqrt hx.le]
  calc
    _ = (b.massParameter^2/D)*D := by dsimp [D]; ring
    _ = b.massParameter^2 := div_mul_cancel₀ _ hD.ne'

theorem ch30_clock_rate (κ r : ℝ) (i : Fin 4) :
    ch26ClockRate (axis 2) (ch30Point κ r i) = if i = 0 then 5*r else 4*r := by
  unfold ch26ClockRate
  rw [ch30_energy_point]
  fin_cases i <;> norm_num [ch30Energy, axis, vec3, dot3, Fin.sum_univ_succ]

theorem ch30_positive_clock_support (κ r : ℝ) (hr : 0 < r) (i : Fin 4) :
    0 < ch26ClockRate (axis 2) (ch30Point κ r i) := by
  rw [ch30_clock_rate]
  split <;> positivity

theorem ch30_clock_mean_lower (κ r : ℝ) (hr : 0 < r) (w : Ch26Distribution (Fin 4)) :
    4*r ≤ ch26Mean w (fun i => ch26ClockRate (axis 2) (ch30Point κ r i)) := by
  rw [← ch26_mean_const w (4*r)]
  apply ch26_mean_mono
  intro i
  rw [ch30_clock_rate]
  split <;> linarith

theorem ch30_clock_forward (b : ModelParameters) (κ r : ℝ) (hr : 0 < r)
    (i : Fin 4) : StrictMono (fun s : ℝ => ch26ClockRead (axis 2)
      (ch20ConstraintFlow b s (ch30Point κ r i))) := by
  intro s t hst
  change
    ch26ClockRead (axis 2)
      (ch20ConstraintFlow b s (ch30Point κ r i)) <
    ch26ClockRead (axis 2)
      (ch20ConstraintFlow b t (ch30Point κ r i))
  rw [ch26_clock_read_flow, ch26_clock_read_flow]
  have hp := mul_lt_mul_of_pos_right hst
    (ch30_positive_clock_support κ r hr i)
  linarith only [hp]

theorem ch30_mean_clock_forward (b : ModelParameters) (κ r : ℝ) (hr : 0 < r)
    (w : Ch26Distribution (Fin 4)) :
    StrictMono (fun s : ℝ => ch26Mean w (fun i =>
      ch26ClockRead (axis 2) (ch26Flow b (ch30Point κ r) s i))) := by
  apply ch26_clock_mean_strictMono
  exact lt_of_lt_of_le (by positivity : 0 < 4*r) (ch30_clock_mean_lower κ r hr w)

/-- 全許容モードで正の自由流。分散が零であるとは要求しない。 -/
theorem ch30_no_reverse (κ r : ℝ) (hr : 0 < r) (w : Ch26Distribution (Fin 4)) :
    ch26NonpositiveWeight w (fun i => ch26ClockRate (axis 2) (ch30Point κ r i)) = 0 := by
  unfold ch26NonpositiveWeight ch26Mean
  apply Finset.sum_eq_zero
  intro i _
  simp [not_le_of_gt (ch30_positive_clock_support κ r hr i)]

/-- 線形時計は位相対応の空間変位に対して厳密に固定されない。 -/
theorem ch30_geometric_clock_shift (κ : ℝ) (dx : Vec3) :
    dot3 (axis 2) (ch30Lift κ dx) = κ*dx 2 := by
  rw [ch30_lift_apply, dot3_smul_right]
  norm_num [axis, dot3, Fin.sum_univ_succ]

theorem ch30_not_fixed (κ : ℝ) (hκ : κ ≠ 0) :
    ¬ (∀ dx : Vec3, dot3 (axis 2) (ch30Lift κ dx) = 0) := by
  intro h
  have he := h (axis 2)
  rw [ch30_geometric_clock_shift] at he
  norm_num [axis] at he
  exact hκ he

/-! ## 30.3　同じ四モード上の有限時計POVM -/

/-- 実部・虚部の二乗和。 -/
def ch30Square (z : ℂ) : ℝ := z.re^2+z.im^2

def ch30Total (u : TemporalAmplitude (Fin 4)) : ℝ :=
  ch30Square (u 0)+ch30Square (u 1)+ch30Square (u 2)+ch30Square (u 3)

def ch30Cross (u : TemporalAmplitude (Fin 4)) : ℂ := u 0 * star (u 1)

def ch30Sign (q : Bool) : ℝ := if q then -1 else 1

/-- lam∈[0,1] が時計のコントラスト。残り二モードは公平な雑音として読む。
    q=false が + ポート、q=true が - ポート。非規格化入力にも線形な重み。 -/
def ch30ClockRead (lam : ℝ) (q : Bool) (u : TemporalAmplitude (Fin 4)) : ℝ :=
  ch30Total u/2 + ch30Sign q*lam*(ch30Cross u).re

/-- E± = I/2 ± lam(|0><1|+|1><0|)/2。 -/
def ch30ClockEffect (lam : ℝ) (q : Bool) : Ch2Matrix (Fin 4) :=
  fun i j => if i = j then (1/2 : ℂ)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      then ((ch30Sign q*lam/2 : ℝ) : ℂ) else 0

theorem ch30_square_born (z : ℂ) : ch30Square z = ‖z‖^2 := by
  have h := congrArg Complex.re (ch2_mul_star_self z)
  simpa [ch30Square, Complex.mul_re, Complex.star_def, pow_two] using h

theorem ch30_total_weight (u : TemporalAmplitude (Fin 4)) : ch30Total u = totalWeight u := by
  simp [ch30Total, totalWeight, bornWeight, ch30_square_born, Fin.sum_univ_succ] <;> ring

theorem ch30_cross_bound (u : TemporalAmplitude (Fin 4)) :
    |(ch30Cross u).re| ≤ ch30Total u/2 := by
  rw [abs_le]
  unfold ch30Cross ch30Total ch30Square
  simp [Complex.mul_re, Complex.star_def]
  constructor <;> nlinarith [sq_nonneg ((u 0).re+(u 1).re),
    sq_nonneg ((u 0).im+(u 1).im), sq_nonneg ((u 0).re-(u 1).re),
    sq_nonneg ((u 0).im-(u 1).im), sq_nonneg (u 2).re, sq_nonneg (u 2).im,
    sq_nonneg (u 3).re, sq_nonneg (u 3).im]

theorem ch30_total_nonneg (u : TemporalAmplitude (Fin 4)) : 0 ≤ ch30Total u := by
  unfold ch30Total ch30Square
  positivity

theorem ch30_read_nonneg (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (q : Bool) (u : TemporalAmplitude (Fin 4)) : 0 ≤ ch30ClockRead lam q u := by
  have h := ch30_cross_bound u
  have hT := ch30_total_nonneg u
  have hb := (abs_le.mp h)
  have hl := mul_le_mul_of_nonneg_left hb.1 h0
  have hu := mul_le_mul_of_nonneg_left hb.2 h0
  have ht := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ch30Total u/2 by linarith)
  cases q <;> simp [ch30ClockRead, ch30Sign] <;> nlinarith only [hl,hu,ht]

theorem ch30_read_complete (lam : ℝ) (u : TemporalAmplitude (Fin 4)) :
    ch30ClockRead lam false u + ch30ClockRead lam true u = ch30Total u := by
  simp [ch30ClockRead, ch30Sign] <;> ring

theorem ch30_effect_hermitian (lam : ℝ) (q : Bool) : Ch14Hermitian (ch30ClockEffect lam q) := by
  intro i j
  fin_cases i <;> fin_cases j <;> cases q <;> norm_num [ch30ClockEffect, ch30Sign]

theorem ch30_effect_complete (lam : ℝ) (i j : Fin 4) :
    ch30ClockEffect lam false i j + ch30ClockEffect lam true i j = ch23Identity i j := by
  fin_cases i <;> fin_cases j <;> norm_num [ch30ClockEffect, ch30Sign, ch23Identity] <;> ring

/-- 効果の二次形式と時計確率が一致する。 -/
theorem ch30_effect_read (lam : ℝ) (q : Bool) (u : TemporalAmplitude (Fin 4)) :
    (ch2Quadratic (ch30ClockEffect lam q) u).re = ch30ClockRead lam q u := by
  rw [ch24_quadratic_inner]
  cases q <;> norm_num [temporalInner, ch5Apply, ch30ClockEffect, ch30ClockRead,
    ch30Total, ch30Square, ch30Cross, ch30Sign, Fin.sum_univ_succ,
    Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- 有限 POVM の三条件：Hermitian・正・完全性。混合状態へも線形に拡張可能。 -/
theorem ch30_covariant_clock_povm (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (∀ q, Ch14Hermitian (ch30ClockEffect lam q)) ∧
    (∀ q (u : TemporalAmplitude (Fin 4)), 0 ≤ (ch2Quadratic (ch30ClockEffect lam q) u).re) ∧
    (∀ i j, ch30ClockEffect lam false i j + ch30ClockEffect lam true i j = ch23Identity i j) := by
  refine ⟨ch30_effect_hermitian lam, ?_, ch30_effect_complete lam⟩
  intro q u
  rw [ch30_effect_read]
  exact ch30_read_nonneg lam h0 h1 q u

theorem ch30_read_probability (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (u : TemporalAmplitude (Fin 4)) (hu : IsNormalized u) (q : Bool) :
    0 ≤ ch30ClockRead lam q u ∧ ch30ClockRead lam q u ≤ 1 := by
  have ht : ch30Total u = 1 := (ch30_total_weight u).trans (show totalWeight u = 1 from hu)
  have hc := ch30_read_complete lam u
  rw [ht] at hc
  refine ⟨ch30_read_nonneg lam h0 h1 q u, ?_⟩
  cases q
  · linarith [ch30_read_nonneg lam h0 h1 true u]
  · linarith [ch30_read_nonneg lam h0 h1 false u]

/-! ## 30.4　時間的並進による共変性（Z/2 周期時計） -/

/-- Ch20 と同じ角度の位相乗算。流全体ではなく時間座標の並進である。 -/
def ch30Angle (b : ModelParameters) (r : ℝ) (a : Vec3) (i : Fin 4) : ℝ :=
  -dot3 (ch30Energy r i) a/b.hbar

def ch30Shift (b : ModelParameters) (r : ℝ) (a : Vec3)
    (u : TemporalAmplitude (Fin 4)) : TemporalAmplitude (Fin 4) :=
  ch22PhaseAction (fun i => phase (ch30Angle b r a i)) u

theorem ch30_shift_inner (b : ModelParameters) (r : ℝ) (a : Vec3) :
    Ch5InnerPreserving (ch30Shift b r a) := ch22_phase_inner _ (fun _ => phase_norm _)

theorem ch30_shift_born (b : ModelParameters) (r : ℝ) (a : Vec3)
    (u : TemporalAmplitude (Fin 4)) (i : Fin 4) :
    bornWeight (ch30Shift b r a u) i = bornWeight u i :=
  ch22_phase_born _ (fun _ => phase_norm _) u i

theorem ch30_shift_total (b : ModelParameters) (r : ℝ) (a : Vec3)
    (u : TemporalAmplitude (Fin 4)) : ch30Total (ch30Shift b r a u) = ch30Total u := by
  rw [ch30_total_weight, ch30_total_weight]
  unfold totalWeight
  exact Finset.sum_congr rfl (fun i _ => ch30_shift_born b r a u i)

theorem ch30_shift_charge (b : ModelParameters) (r : ℝ) (a : Vec3)
    (q : Fin 4 → ℝ) (u : TemporalAmplitude (Fin 4)) :
    ch5Expectation q (ch30Shift b r a u) = ch5Expectation q u :=
  ch22_phase_charge _ (fun _ => phase_norm _) q u

theorem ch30_shift_kernel (b : ModelParameters) (r : ℝ) (a : Vec3)
    (C : Fin 4 → ℝ) (u : TemporalAmplitude (Fin 4)) (hu : ch5DiagonalAction C u = 0) :
    ch5DiagonalAction C (ch30Shift b r a u) = 0 :=
  ch22_phase_preserves_kernel _ C u hu

theorem ch30_shift_add (b : ModelParameters) (r : ℝ) (a d : Vec3)
    (u : TemporalAmplitude (Fin 4)) :
    ch30Shift b r (a+d) u = ch30Shift b r a (ch30Shift b r d u) := by
  funext i
  have h : ch30Angle b r (a+d) i = ch30Angle b r a i+ch30Angle b r d i := by
    unfold ch30Angle
    rw [dot3_add_right]
    ring
  simp only [ch30Shift, ch22PhaseAction, h, phase_add]
  ring

/-- 同じ位相乗算が、位相対応により空間側の局所並進指標にもなる。 -/
theorem ch30_shift_spatial (b : ModelParameters) (κ r : ℝ) (dx : Vec3)
    (u : TemporalAmplitude (Fin 4)) (i : Fin 4) :
    ch30Shift b r (ch30Lift κ dx) u i =
      phase (dot3 (ch30Momentum κ r i) dx / b.hbar) * u i := by
  change
    phase (-dot3 (ch30Energy r i) (ch30Lift κ dx) / b.hbar) * u i =
      phase (dot3 (ch30Momentum κ r i) dx / b.hbar) * u i
  rw [ch30_phase_transfer κ r i dx]

/-- 時計はモード0と1の相対位相に感応する。 -/
theorem ch30_shift_cross (b : ModelParameters) (r : ℝ) (a : Vec3)
    (u : TemporalAmplitude (Fin 4)) :
    ch30Cross (ch30Shift b r a u) =
      phase (ch30Angle b r a 0-ch30Angle b r a 1)*ch30Cross u := by
  unfold ch30Cross ch30Shift ch22PhaseAction
  rw [star_mul, ch6_star_phase, sub_eq_add_neg, phase_add]
  ring

/-- 時計が感応する角度は、三方向の全相対位相のうち一つの差である。 -/
theorem ch30_gap_angle (b : ModelParameters) (r : ℝ) (a : Vec3) :
    ch30Angle b r a 0-ch30Angle b r a 1 = r*(3*a 0-a 2)/b.hbar := by
  norm_num [ch30Angle, ch30Energy, dot3, vec3, Fin.sum_univ_succ] <;> ring

/-- この平面内の並進は時計統計を厳密に保存する。全変位での固定ではない。
    幾何学的な時計射影 a₂ は必ずしも零ではない。 -/
theorem ch30_clock_blind_plane (b : ModelParameters) (r lam : ℝ) (a : Vec3)
    (ha : a 2 = 3*a 0) (q : Bool) (u : TemporalAmplitude (Fin 4)) :
    ch30ClockRead lam q (ch30Shift b r a u) = ch30ClockRead lam q u := by
  have hgap : ch30Angle b r a 0-ch30Angle b r a 1 = 0 := by
    rw [ch30_gap_angle, ha, sub_self, mul_zero, zero_div]
  unfold ch30ClockRead
  rw [ch30_shift_total, ch30_shift_cross, hgap, ch28_phase_zero, one_mul]

/-- z 方向の時計半周期。ℏ/r により較正。 -/
def ch30HalfTurn (b : ModelParameters) (r : ℝ) : Vec3 := vec3 0 0 (Real.pi*b.hbar/r)

theorem ch30_half_angle (b : ModelParameters) (r : ℝ) (hr : r ≠ 0) (i : Fin 4) :
    ch30Angle b r (ch30HalfTurn b r) i = if i = 0 then -5*Real.pi else -4*Real.pi := by
  have hh := ne_of_gt b.hbar_pos
  fin_cases i <;> norm_num [ch30Angle, ch30Energy, ch30HalfTurn, dot3, vec3,
    Fin.sum_univ_succ] <;> field_simp [hr,hh] <;> ring

theorem ch30_phase_neg_pi : phase (-Real.pi) = -1 := by
  rw [← ch6_star_phase, ch6_phase_pi]
  norm_num

theorem ch30_phase_neg_four_pi : phase (-4*Real.pi) = 1 := by
  rw [show -4*Real.pi = ((-Real.pi)+(-Real.pi))+((-Real.pi)+(-Real.pi)) by ring]
  norm_num [phase_add, ch30_phase_neg_pi]

theorem ch30_phase_neg_five_pi : phase (-5*Real.pi) = -1 := by
  rw [show -5*Real.pi = -4*Real.pi+(-Real.pi) by ring, phase_add,
    ch30_phase_neg_four_pi, ch30_phase_neg_pi, one_mul]

/-- 実際の時間並進が時計の有限群作用を与える。 -/
def ch30Tick (u : TemporalAmplitude (Fin 4)) : TemporalAmplitude (Fin 4) :=
  fun i => if i = 0 then -u i else u i

theorem ch30_tick_involution (u : TemporalAmplitude (Fin 4)) : ch30Tick (ch30Tick u) = u := by
  funext i
  by_cases hi : i = 0 <;> simp [ch30Tick,hi]

theorem ch30_half_shift (b : ModelParameters) (r : ℝ) (hr : r ≠ 0)
    (u : TemporalAmplitude (Fin 4)) :
    ch30Shift b r (ch30HalfTurn b r) u = ch30Tick u := by
  have h4 : phase (-(4 * Real.pi)) = 1 := by
    rw [show -(4 * Real.pi) = -4 * Real.pi by ring]
    exact ch30_phase_neg_four_pi
  have h5 : phase (-(5 * Real.pi)) = -1 := by
    rw [show -(5 * Real.pi) = -5 * Real.pi by ring]
    exact ch30_phase_neg_five_pi
  funext i
  simp only [ch30Shift, ch22PhaseAction,
    ch30_half_angle b r hr, ch30Tick]
  by_cases hi : i = 0
  · simp only [if_pos hi, neg_mul, h5, neg_one_mul, one_mul]
  · simp only [if_neg hi, neg_mul, h4, one_mul]

theorem ch30_tick_covariance (lam : ℝ) (q : Bool) (u : TemporalAmplitude (Fin 4)) :
    ch30ClockRead lam q (ch30Tick u) = ch30ClockRead lam (!q) u := by
  cases q <;> simp [ch30ClockRead, ch30Total, ch30Square, ch30Cross, ch30Sign, ch30Tick,
    Complex.mul_re, Complex.star_def] <;> ring

/-- 効果行列自体も有限群の作用で交換される。符号作用は自己共役。 -/
def ch30TickFactor (i : Fin 4) : ℂ := if i = 0 then -1 else 1

theorem ch30_effect_covariance (lam : ℝ) (q : Bool) :
    ch2RephaseMatrix ch30TickFactor (ch30ClockEffect lam q) = ch30ClockEffect lam (!q) := by
  funext i j
  fin_cases i <;> fin_cases j <;> cases q <;>
    norm_num [ch2RephaseMatrix, ch30TickFactor, ch30ClockEffect, ch30Sign] <;> ring

theorem ch30_half_turn_covariance (b : ModelParameters) (r lam : ℝ) (hr : r ≠ 0)
    (q : Bool) (u : TemporalAmplitude (Fin 4)) :
    ch30ClockRead lam q (ch30Shift b r (ch30HalfTurn b r) u) = ch30ClockRead lam (!q) u := by
  rw [ch30_half_shift b r hr, ch30_tick_covariance]

/-- 周期は有限群上でのもの。実数全体の単調な時計を構成したわけではない。 -/
theorem ch30_two_ticks (b : ModelParameters) (r : ℝ) (hr : r ≠ 0)
    (u : TemporalAmplitude (Fin 4)) :
    ch30Shift b r (ch30HalfTurn b r+ch30HalfTurn b r) u = u := by
  rw [ch30_shift_add, ch30_half_shift b r hr, ch30_half_shift b r hr, ch30_tick_involution]

/-! ## 30.5　厳密な時計固定の障害 -/

/-- 位相分離から共通写像の単射性を得る。 -/
theorem ch30_relative_injective {I : Type} (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3)
    (hsep : ∀ dx : Vec3, (∀ i j, dot3 (p i-p j) dx = 0) → dx = 0)
    (hphase : ∀ i j dx, -dot3 (E i-E j) (F dx) = dot3 (p i-p j) dx) :
    Function.Injective F := by
  intro x y hxy
  have hz : F (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hd : x-y = 0 := hsep (x-y) (fun i j => by
    rw [← hphase i j (x-y), hz]
    simp [dot3])
  exact sub_eq_zero.mp hd

/-- 同じ三次元空間の線形自己写像では単射性と全射性が一致する。 -/
theorem ch30_relative_surjective {I : Type}
    (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3)
    (hsep : ∀ dx : Vec3,
      (∀ i j, dot3 (p i - p j) dx = 0) → dx = 0)
    (hphase : ∀ i j dx,
      -dot3 (E i - E j) (F dx) = dot3 (p i - p j) dx) :
    Function.Surjective F := by
  have hi := ch30_relative_injective p E F hsep hphase
  have hk : LinearMap.ker F = ⊥ :=
    LinearMap.ker_eq_bot.mpr hi
  have hiff : LinearMap.ker F = ⊥ ↔ LinearMap.range F = ⊤ :=
    LinearMap.ker_eq_bot_iff_range_eq_top
  have hr : LinearMap.range F = ⊤ := hiff.mp hk
  exact LinearMap.range_eq_top.mp hr

/-- 抽象的な厳密固定障害。状態空間 S は許容状態だけでもよいが、
    非自明な時計の進行を同じ並進により実現できることを要する。 -/
theorem ch30_strict_clock_obstruction {S R : Type} (F : Vec3 →ₗ[ℝ] Vec3)
    (hF : Function.Surjective F) (U : Vec3 → S → S) (read : R → S → ℝ)
    (hclock : ∃ a s q, read q (U a s) ≠ read q s) :
    ¬ (∀ dx s q, read q (U (F dx) s) = read q s) := by
  intro h
  obtain ⟨a,s,q,hn⟩ := hclock
  obtain ⟨dx,hdx⟩ := hF a
  exact hn (by simpa only [hdx] using h dx s q)

/-- 同じ証明は有限精度にも適用できる：全射なら時計が識別できる
    任意の並進についても同じ誤差上限を課すことになる。 -/
theorem ch30_uniform_error_obstruction {S R : Type} (F : Vec3 →ₗ[ℝ] Vec3)
    (hF : Function.Surjective F) (U : Vec3 → S → S) (read : R → S → ℝ)
    (ε : ℝ) (hclock : ∃ a s q, ε < |read q (U a s)-read q s|) :
    ¬ (∀ dx s q, |read q (U (F dx) s)-read q s| ≤ ε) := by
  intro h
  obtain ⟨a,s,q,hn⟩ := hclock
  obtain ⟨dx,hdx⟩ := hF a
  exact (not_le_of_gt hn) (by simpa only [hdx] using h dx s q)

/-! ## 30.6　近似的な時計固定と識別能のトレードオフ -/

/-- |u0||u1|≤総重み/2。 -/
theorem ch30_pair_norm_bound (u : TemporalAmplitude (Fin 4)) :
    ‖ch30Cross u‖ ≤ ch30Total u/2 := by
  unfold ch30Cross ch30Total
  simp only [norm_mul, norm_star, ch30_square_born]
  nlinarith [sq_nonneg (‖u 0‖-‖u 1‖), sq_nonneg ‖u 2‖, sq_nonneg ‖u 3‖]

/-- 二結果の規格化確率分布では片方の確率差の絶対値が全変動距離。
    以下は非規格化入力にも成り立つ重み付き上限。 -/
theorem ch30_approximate_clock_compatibility (b : ModelParameters) (r lam : ℝ)
    (hlam : 0 ≤ lam) (a : Vec3) (q : Bool) (u : TemporalAmplitude (Fin 4)) :
    |ch30ClockRead lam q (ch30Shift b r a u)-ch30ClockRead lam q u| ≤
      lam * ‖phase (ch30Angle b r a 0-ch30Angle b r a 1)-1‖ * ch30Total u/2 := by
  let g := phase (ch30Angle b r a 0-ch30Angle b r a 1)
  have he : ch30ClockRead lam q (ch30Shift b r a u)-ch30ClockRead lam q u =
      ch30Sign q*lam*((g-1)*ch30Cross u).re := by
    unfold ch30ClockRead
    rw [ch30_shift_total, ch30_shift_cross]
    change _ = ch30Sign q*lam*((g-1)*ch30Cross u).re
    simp only [sub_mul, one_mul, Complex.sub_re]
    change ch30Total u/2+ch30Sign q*lam*(g*ch30Cross u).re -
      (ch30Total u/2+ch30Sign q*lam*(ch30Cross u).re) = _
    ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg hlam]
  have hs : |ch30Sign q| = 1 := by cases q <;> norm_num [ch30Sign]
  rw [hs,one_mul]
  calc
    _ ≤ lam*‖(g-1)*ch30Cross u‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hlam
    _ = lam*‖g-1‖*‖ch30Cross u‖ := by rw [norm_mul]; ring
    _ ≤ lam*‖g-1‖*(ch30Total u/2) :=
      mul_le_mul_of_nonneg_left (ch30_pair_norm_bound u) (mul_nonneg hlam (norm_nonneg _))
    _ = _ := by dsimp [g]; ring

/-- 全変位に対する上限 lam。雑音を増やせば小さくなるが、時計の識別能も低下。 -/
theorem ch30_uniform_clock_bound (b : ModelParameters) (r lam : ℝ) (hlam : 0 ≤ lam)
    (a : Vec3) (q : Bool) (u : TemporalAmplitude (Fin 4)) (hu : IsNormalized u) :
    |ch30ClockRead lam q (ch30Shift b r a u)-ch30ClockRead lam q u| ≤ lam := by
  have ht : ch30Total u = 1 := (ch30_total_weight u).trans (show totalWeight u = 1 from hu)
  have hg : ‖phase (ch30Angle b r a 0-ch30Angle b r a 1)-1‖ ≤ 2 := by
    calc
      _ ≤ ‖phase (ch30Angle b r a 0-ch30Angle b r a 1)‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [phase_norm,norm_one]; norm_num
  calc
    _ ≤ _ := ch30_approximate_clock_compatibility b r lam hlam a q u
    _ ≤ lam := by rw [ht]; nlinarith [mul_le_mul_of_nonneg_left hg hlam]

/-- 位相差が小さい変位集合に限定する場合、時計を鈍くする必要はない。 -/
theorem ch30_local_clock_bound (b : ModelParameters) (κ r lam ε : ℝ) (hlam : 0 ≤ lam)
    (dx : Vec3) (hlocal : lam*‖phase (ch30Angle b r (ch30Lift κ dx) 0-
      ch30Angle b r (ch30Lift κ dx) 1)-1‖ ≤ 2*ε)
    (u : TemporalAmplitude (Fin 4)) (hu : IsNormalized u) (q : Bool) :
    |ch30ClockRead lam q (ch30Shift b r (ch30Lift κ dx) u)-ch30ClockRead lam q u| ≤ ε := by
  have h := ch30_approximate_clock_compatibility b r lam hlam (ch30Lift κ dx) q u
  rw [show ch30Total u = 1 from (ch30_total_weight u).trans (show totalWeight u = 1 from hu)] at h
  linarith

/-- コントラストを実際に読み出す規格化状態。平方根を使わない複素振幅。 -/
def ch30Probe : TemporalAmplitude (Fin 4) :=
  fun i => if i = 0 ∨ i = 1 then (1/2 : ℂ)+(1/2 : ℂ)*Complex.I else 0

theorem ch30_probe_total : ch30Total ch30Probe = 1 := by
  norm_num [ch30Total,ch30Square,ch30Probe,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im]

theorem ch30_probe_normalized : IsNormalized ch30Probe := by
  change totalWeight ch30Probe = 1
  rw [← ch30_total_weight,ch30_probe_total]

theorem ch30_probe_cross : (ch30Cross ch30Probe).re = 1/2 := by
  norm_num [ch30Cross,ch30Probe,Complex.star_def,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im]

theorem ch30_probe_reads (lam : ℝ) :
    ch30ClockRead lam false ch30Probe = (1+lam)/2 ∧
    ch30ClockRead lam true ch30Probe = (1-lam)/2 := by
  constructor <;> simp [ch30ClockRead,ch30_probe_total,ch30_probe_cross,ch30Sign] <;> ring

theorem ch30_half_turn_contrast (b : ModelParameters) (r lam : ℝ) (hr : r ≠ 0) (hlam : 0 ≤ lam) :
    |ch30ClockRead lam false (ch30Shift b r (ch30HalfTurn b r) ch30Probe)-
      ch30ClockRead lam false ch30Probe| = lam := by
  rw [ch30_half_turn_covariance b r lam hr]
  simp only [Bool.not_false, (ch30_probe_reads lam).1, (ch30_probe_reads lam).2]
  rw [show (1-lam)/2-(1+lam)/2 = -lam by ring, abs_neg, abs_of_nonneg hlam]

/-- 具体的な F は κ≠0 なら全射。 -/
theorem ch30_lift_surjective (κ : ℝ) (hκ : κ ≠ 0) : Function.Surjective (ch30Lift κ) := by
  intro a
  refine ⟨κ⁻¹ • a, ?_⟩
  rw [ch30_lift_apply,smul_smul,mul_inv_cancel₀ hκ,one_smul]

/-- この具体模型では一様近似固定の最良上限はちょうど lam。
    全状態・全変位に対して誤差 ε<lam を要求することはできない。 -/
theorem ch30_sharp_uniform_tradeoff (b : ModelParameters) (κ r lam ε : ℝ)
    (hκ : κ ≠ 0) (hr : r ≠ 0) (hlam : 0 ≤ lam) :
    (∀ dx (u : TemporalAmplitude (Fin 4)), IsNormalized u → ∀ q,
      |ch30ClockRead lam q (ch30Shift b r (ch30Lift κ dx) u)-ch30ClockRead lam q u| ≤ ε) ↔ lam ≤ ε := by
  constructor
  · intro h
    obtain ⟨dx,hdx⟩ := ch30_lift_surjective κ hκ (ch30HalfTurn b r)
    have he := h dx ch30Probe ch30_probe_normalized false
    rw [hdx,ch30_half_turn_contrast b r lam hr hlam] at he
    exact he
  · intro h dx u hu q
    exact le_trans (ch30_uniform_clock_bound b r lam hlam (ch30Lift κ dx) q u hu) h

/-- 非自明な有限時計（lam>0）については、厳密固定は不可能。 -/
theorem ch30_concrete_strict_obstruction (b : ModelParameters) (κ r lam : ℝ)
    (hκ : κ ≠ 0) (hr : r ≠ 0) (hlam : 0 < lam) :
    ¬ (∀ dx (u : TemporalAmplitude (Fin 4)), IsNormalized u → ∀ q,
      ch30ClockRead lam q (ch30Shift b r (ch30Lift κ dx) u) = ch30ClockRead lam q u) := by
  intro h
  have he := (ch30_sharp_uniform_tradeoff b κ r lam 0 hκ hr hlam.le).mp (by
    intro dx u hu q
    rw [h dx u hu q,sub_self,abs_zero])
  exact (not_le_of_gt hlam) he

/-! ## 30.7　統計的安定性との接続および限定 -/

/-- Ch29 の保存的交換条件と同一初期四モードを接続。
    散乱後の許容性や読みの連続性は別の条件であり、自動的ではない。 -/
theorem ch30_interaction_clock_stability (κ r B : ℝ) (hr : 0 < r)
    (hB : B < 4*r) (w : Ch26Distribution (Fin 4))
    (z : ℕ → Fin 4 → PhasePoint) (env : ℕ → Fin 4 → ℝ) (h : ℕ → ℝ) (N : ℕ)
    (hinit : ∀ i, z 0 i = ch30Point κ r i)
    (hcon : ∀ k i, ch29Rate (axis 2) z k i+env k i =
      ch29Rate (axis 2) z (k+1) i+env (k+1) i)
    (hmove : ∀ k ∈ Finset.range N, ∀ i, w.weight i ≠ 0 → |env k i-env 0 i| ≤ B)
    (hstep : ∀ k ∈ Finset.range N, 0 < h k) :
    ch29AnyNonpositive w (Finset.range N) (ch29Increment (axis 2) z h) = 0 := by
  apply ch29_interaction_stability w (axis 2) z env h N (4*r) B hB hcon _ hmove hstep
  intro i _
  unfold ch29Rate
  rw [hinit i,ch30_clock_rate]
  split <;> linarith

/-- 正の進行・全モードの同一質量殻・三方向の位相対応を同時に保証。
    POVM の非自明性と近似固定は上の明示的効果によって別途検査する。 -/
theorem ch30_three_dimensional_phase_example (b : ModelParameters) (κ : ℝ)
    (hκ : κ ≠ 0) (hm : 0 < b.massParameter) (hk : b.lightSpeed^2*κ^2 < 1) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i, phasePointOnShell b (ch30Point κ r i)) ∧
      Ch17Separates (ch30Momentum κ r) ∧
      (∀ i j dx, -dot3 (ch30Energy r i-ch30Energy r j) (ch30Lift κ dx) =
        dot3 (ch30Momentum κ r i-ch30Momentum κ r j) dx) ∧
      (∀ i, 0 < ch26ClockRate (axis 2) (ch30Point κ r i)) := by
  obtain ⟨r,hr,hs⟩ := ch30_radius_exists b κ hm hk
  exact ⟨r,hr,ch30_common_shell b κ r hs,ch30_separates κ r hκ hr.ne',
    ch30_relative_transfer κ r,ch30_positive_clock_support κ r hr⟩

/-- 同一模型で有限 POVM、共変性、質量殻、位相対応、統計的進行、
    近似固定の限界が両立することの証明仕様ではなく具体構成の統合。
    lam>0 により非自明な読出しを要求する。 -/
theorem ch30_statistical_bridge_certificate (b : ModelParameters) (κ lam : ℝ)
    (hκ : κ ≠ 0) (hm : 0 < b.massParameter) (hk : b.lightSpeed^2*κ^2 < 1)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i, phasePointOnShell b (ch30Point κ r i)) ∧
      Ch17Separates (ch30Momentum κ r) ∧
      (∀ i j dx, -dot3 (ch30Energy r i-ch30Energy r j) (ch30Lift κ dx) =
        dot3 (ch30Momentum κ r i-ch30Momentum κ r j) dx) ∧
      (∀ w : Ch26Distribution (Fin 4), ch26NonpositiveWeight w
        (fun i => ch26ClockRate (axis 2) (ch30Point κ r i)) = 0) ∧
      (∀ q, Ch14Hermitian (ch30ClockEffect lam q)) ∧
      (∀ q (u : TemporalAmplitude (Fin 4)), 0 ≤ (ch2Quadratic (ch30ClockEffect lam q) u).re) ∧
      (∀ i j, ch30ClockEffect lam false i j+ch30ClockEffect lam true i j = ch23Identity i j) ∧
      (∀ q u, ch30ClockRead lam q (ch30Shift b r (ch30HalfTurn b r) u) = ch30ClockRead lam (!q) u) ∧
      (∀ ε : ℝ, (∀ dx (u : TemporalAmplitude (Fin 4)), IsNormalized u → ∀ q,
        |ch30ClockRead lam q (ch30Shift b r (ch30Lift κ dx) u)-ch30ClockRead lam q u| ≤ ε) ↔ lam ≤ ε) := by
  obtain ⟨r,hr,hs,hsep,hphase,_⟩ := ch30_three_dimensional_phase_example b κ hκ hm hk
  obtain ⟨hh,hp,hc⟩ := ch30_covariant_clock_povm lam hlam.le hlam1
  exact ⟨r,hr,hs,hsep,hphase,ch30_no_reverse κ r hr,hh,hp,hc,
    ch30_half_turn_covariance b r lam hr.ne',
    fun ε => ch30_sharp_uniform_tradeoff b κ r lam ε hκ hr.ne' hlam.le⟩

/-!
## 30.8　到達点の限定

* Ch20 の障害の前提（固定時計）を弱めた存在構成である。厳密固定の
  障害を反証したのではない。有限 POVM の正性・完全性と確率共変性を
  同一四モードで与えたが、全時刻にわたる実数値の時計ではない。
* 半周期を区別する能力 lam と全変位に対する誤差の最良上限 lam は等しい。
  よって、全変位に対する高精度な時計固定と高コントラストな読みの
  両立はできない。局所変位集合では位相差に応じてより強い上限を持つ。
* 時計の自由流の単調性は、時計読みの操作的な単調性ではない。周期を
  数える記録、読出しのバックアクション、較正は別に構成する必要がある。
* 相対位相の方向分離は実数線形条件であり、有限位相の大域的な単射性、
  連続位置の Born 確率、F と W の物理的同一性を意味しない。
-/

#print axioms ch30_common_shell
#print axioms ch30_separates
#print axioms ch30_three_dimensional_phase_example
#print axioms ch30_mean_clock_forward
#print axioms ch30_covariant_clock_povm
#print axioms ch30_effect_covariance
#print axioms ch30_half_turn_covariance
#print axioms ch30_clock_blind_plane
#print axioms ch30_relative_surjective
#print axioms ch30_strict_clock_obstruction
#print axioms ch30_approximate_clock_compatibility
#print axioms ch30_sharp_uniform_tradeoff
#print axioms ch30_concrete_strict_obstruction
#print axioms ch30_interaction_clock_stability
#print axioms ch30_statistical_bridge_certificate

#print axioms ch30_energy_point
#print axioms ch30_clock_forward
#print axioms ch30_shift_spatial
#print axioms ch30_half_shift
#print axioms ch30_relative_injective
#print axioms ch30_relative_surjective
#print axioms ch30_half_turn_contrast
#print axioms ch30_statistical_bridge_certificate

end TemporalReconstruction
