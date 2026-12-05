module

public import PhaseSpace.Ch03_Obstruction

/-!
# 第二部　時間的構造と古典時計の構成
# 第四章　時間的幾何構造と共役量の量子化
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応する Mathlib を想定する。実コンパイルは未確認。
第一〜第三章の定義と定理を継承する。

### 継承する入力と本章の比較条件
F1–F4、B1–B4 は第一・第二章の区分を継承する。
G1. 時間的並進候補として第一章の指標 exp(-i E·dT/ℏ) を採用する。
    指標を採用することと物理的な発展生成子を同定することは別である。
G2. 周期 L>0 を課す場合、モードの複素振幅自体が周期を持つ（ねじれなし）。
    周期性は全模型の共通仮定ではない。射影的周期性やねじれ境界条件は別模型。
G3. 有限周期模型では N 個の格子点と巡回シフトを採用する。
    格子幅 a>0 の最近接差分を離散作用素の候補として比較する。
    この差分の局所性・係数・物理的意味は三次元性のみからは従わない。

### 模型の比較
M1: 局所的 R^3 の時間的並進（非周期）。
M2: 一方向の時計候補と二方向の円周（周期条件を課す）。
M3: 一方向の時計候補と二方向の有限巡回格子。
M4: 三方向に有限または連続の量子的自由度を残す候補。
円周商多様体や連続 Hilbert 空間の完全な構成は本章では行わない。
周期条件は座標の被覆上で検証する。

### 証明範囲
連続変位の指標・生成子候補、周期条件と整数共役量の同値性、
有限巡回格子の原始根・シフト・位相演算子・Weyl 関係、
ℓ² 重みの保存、最近接差分の固有モードと非負固有値、
有限内部格子の状態数と第三章の容量障害との接続。
シフトの N 回合成が恒等となることの独立した形式化、全方向の演算子の
Hilbert空間上での統合、Fourierモードの完全性、有限モードの連続波長近似の
誤差評価や作用素収束、時計の物理的同定、
相互作用、空間観測量・空間CCRの創発は未決である。

実行：lake build +PhaseSpace.Ch04_Temporal
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 4.1　連続時間並進の指標と共役量の候補 -/

/-- 任意の時間モードに対する候補共役量の対角作用。 -/
def ch4EnergyAction {I : Type} (E : I → EnergyVector) (a : TemporalIndex)
    (u : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => (E i a : ℂ) * u i

/-- 方向 d に沿った候補生成子。物理的な時計方向を固定しない。 -/
def ch4DirectionalEnergy {I : Type} (E : I → EnergyVector) (d : Vec3)
    (u : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => (dot3 (E i) d : ℂ) * u i

theorem ch4_rotate_zero {I : Type} (b : ModelParameters) (E : I → EnergyVector)
    (u : TemporalAmplitude I) : temporalRotate b E 0 u = u := by
  funext i
  simp [temporalRotate, temporalCharacter_zero]

theorem ch4_rotate_inverse {I : Type} (b : ModelParameters) (E : I → EnergyVector)
    (s : Vec3) (u : TemporalAmplitude I) :
    temporalRotate b E (-s) (temporalRotate b E s u) = u := by
  rw [← temporalRotate_compose, neg_add_cancel, ch4_rotate_zero]

theorem ch4_rotate_commute {I : Type} (b : ModelParameters) (E : I → EnergyVector)
    (s t : Vec3) (u : TemporalAmplitude I) :
    temporalRotate b E s (temporalRotate b E t u) =
      temporalRotate b E t (temporalRotate b E s u) := by
  rw [← temporalRotate_compose, ← temporalRotate_compose, add_comm s t]

theorem ch4_directional_phase (b : ModelParameters) (E d : Vec3) (s : ℝ) :
    temporalPhase b E (s • d) = s * (-dot3 E d / b.hbar) := by
  rw [temporalPhase, dot3_smul_right]
  ring

/-- 指標は実パラメータに関して連続である。 -/
theorem ch4_directional_continuous (b : ModelParameters) (E d : Vec3) :
    Continuous (fun s : ℝ => temporalCharacter b E (s • d)) := by
  have hf : (fun s : ℝ => temporalCharacter b E (s • d)) =
      (fun s : ℝ => Complex.exp (Complex.I * ((s * (-dot3 E d / b.hbar) : ℝ) : ℂ))) := by
    funext s
    rw [temporalCharacter, ch4_directional_phase]
    rfl
  rw [hf]
  fun_prop

/-- 連続指標の一モード微分。時間パラメータ s は並進のパラメータであって、
    古典時計であるとはまだ仮定しない。 -/
theorem ch4_character_deriv (A : ℂ) (k s : ℝ) :
    HasDerivAt (fun t : ℝ => A * phase (t * k))
      ((Complex.I * (k : ℂ)) * (A * phase (s * k))) s := by
  unfold phase
  have h : HasDerivAt (fun t : ℝ => t * k) k s := by
    simpa using (hasDerivAt_id s).mul_const k
  have hc := h.ofReal_comp
  have he := (hc.const_mul Complex.I).cexp.const_mul A
  convert he using 1 <;> ring

/-- 指標から読み取った微分生成子。選んだ方向への射影 E·d が現れる。 -/
theorem ch4_rotate_direction_deriv {I : Type} (b : ModelParameters)
    (E : I → EnergyVector) (d : Vec3) (u : TemporalAmplitude I) (i : I) (s : ℝ) :
    HasDerivAt (fun t : ℝ => temporalRotate b E (t • d) u i)
      ((Complex.I * ((-dot3 (E i) d / b.hbar : ℝ) : ℂ)) *
        temporalRotate b E (s • d) u i) s := by
  have hf : (fun t : ℝ => temporalRotate b E (t • d) u i) =
      (fun t : ℝ => u i * phase (t * (-dot3 (E i) d / b.hbar))) := by
    funext t
    simp only [temporalRotate, temporalCharacter, ch4_directional_phase]
    ring
  have hs := congrFun hf s
  rw [hf, hs]
  exact ch4_character_deriv (u i) (-dot3 (E i) d / b.hbar) s

/-! ## 4.2　周期性と整数共役量
周期境界は複素振幅そのものに課す。確率のみの周期性からは導出しない。
-/

theorem ch4_phase_eq_one_iff (s : ℝ) :
    phase s = 1 ↔ ∃ k : ℤ, s = (k : ℝ) * (2 * Real.pi) := by
  unfold phase
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, ?_⟩
    have hi := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.mul_re, mul_assoc] using hi
  · rintro ⟨k, hk⟩
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast <;> ring

/-- 一方向のねじれなし周期モード。 -/
def ch4LineCharacter (b : ModelParameters) (e s : ℝ) : ℂ :=
  phase (-e * s / b.hbar)

def Ch4PeriodicMode (b : ModelParameters) (e L : ℝ) : Prop :=
  ∀ s : ℝ, ch4LineCharacter b e (s + L) = ch4LineCharacter b e s

theorem ch4_lineCharacter_add (b : ModelParameters) (e s t : ℝ) :
    ch4LineCharacter b e (s + t) = ch4LineCharacter b e s * ch4LineCharacter b e t := by
  unfold ch4LineCharacter
  rw [show -e * (s + t) / b.hbar = -e * s / b.hbar + -e * t / b.hbar by ring]
  exact phase_add _ _

theorem ch4_periodic_iff_endpoint (b : ModelParameters) (e L : ℝ) :
    Ch4PeriodicMode b e L ↔ ch4LineCharacter b e L = 1 := by
  constructor
  · intro h
    have h0 := h 0
    simpa [ch4LineCharacter, phase] using h0
  · intro h s
    rw [ch4_lineCharacter_add, h, mul_one]

/-- EL = 2πℏk。符号規約による整数の符号は吸収する。 -/
theorem ch4_periodic_quantization (b : ModelParameters) (e L : ℝ) :
    Ch4PeriodicMode b e L ↔ ∃ k : ℤ, e * L = 2 * Real.pi * b.hbar * (k : ℝ) := by
  rw [ch4_periodic_iff_endpoint, ch4LineCharacter, ch4_phase_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := (div_eq_iff (ne_of_gt b.hbar_pos)).mp hk
    push_cast
    linear_combination -h
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    apply (div_eq_iff (ne_of_gt b.hbar_pos)).mpr
    push_cast
    linear_combination -hk

/-- 正の周期 L を与えた場合の候補離散スペクトル。 -/
theorem ch4_periodic_energy_spectrum (b : ModelParameters) (e L : ℝ) (hL : 0 < L) :
    Ch4PeriodicMode b e L ↔ ∃ k : ℤ, e = 2 * Real.pi * b.hbar * (k : ℝ) / L := by
  rw [ch4_periodic_quantization]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (eq_div_iff (ne_of_gt hL)).mpr hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (eq_div_iff (ne_of_gt hL)).mp hk⟩

/-- 周期を課さない場合にも任意の e に対して指標の合成則が成立する。 -/
theorem ch4_nonperiodic_no_discrete_requirement (b : ModelParameters) (e : ℝ) :
    ∀ s t : ℝ, ch4LineCharacter b e (s + t) =
      ch4LineCharacter b e s * ch4LineCharacter b e t := ch4_lineCharacter_add b e

theorem ch4_dot_axis (E : Vec3) (j : Fin 3) : dot3 E (axis j) = E j := by
  fin_cases j <;> norm_num [dot3, axis]

/-- 各方向の周期を独立に課す。全三方向を周期化する必要はない。 -/
def Ch4AxisPeriodic (b : ModelParameters) (E : Vec3) (j : Fin 3) (L : ℝ) : Prop :=
  ∀ T : Vec3, temporalCharacter b E (T + L • axis j) = temporalCharacter b E T

theorem ch4_axis_periodic_iff (b : ModelParameters) (E : Vec3) (j : Fin 3) (L : ℝ) :
    Ch4AxisPeriodic b E j L ↔ Ch4PeriodicMode b (E j) L := by
  have hc : temporalCharacter b E (L • axis j) = ch4LineCharacter b (E j) L := by
    unfold temporalCharacter temporalPhase ch4LineCharacter
    rw [dot3_smul_right, ch4_dot_axis]
    apply congrArg phase
    ring
  rw [ch4_periodic_iff_endpoint, ← hc]
  constructor
  · intro h
    have h0 := h 0
    simpa only [zero_add, temporalCharacter_zero] using h0
  · intro h T
    rw [temporalCharacter_add, h, mul_one]

theorem ch4_axis_energy_spectrum (b : ModelParameters) (E : Vec3) (j : Fin 3)
    (L : ℝ) (hL : 0 < L) :
    Ch4AxisPeriodic b E j L ↔ ∃ k : ℤ, E j = 2 * Real.pi * b.hbar * (k : ℝ) / L := by
  rw [ch4_axis_periodic_iff, ch4_periodic_energy_spectrum b (E j) L hL]

/-- 例えば T¹,T² の二方向のみを周期化した場合の質量殻の成分制約。
    E₀ は残りの座標成分であり、実際の観測エネルギーとはまだ同定しない。 -/
theorem ch4_shell_two_periods (b : ModelParameters) (p E : Vec3)
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h₁ : Ch4AxisPeriodic b E 1 L₁) (h₂ : Ch4AxisPeriodic b E 2 L₂)
    (hs : onFreeMassShell b p E) :
    ∃ k₁ k₂ : ℤ,
      E 1 = 2 * Real.pi * b.hbar * (k₁ : ℝ) / L₁ ∧
      E 2 = 2 * Real.pi * b.hbar * (k₂ : ℝ) / L₂ ∧
      (E 0)^2 = b.lightSpeed^2 * normSquared p + b.massParameter^2 -
        (2 * Real.pi * b.hbar * (k₁ : ℝ) / L₁)^2 -
        (2 * Real.pi * b.hbar * (k₂ : ℝ) / L₂)^2 := by
  obtain ⟨k₁, hk₁⟩ := (ch4_axis_energy_spectrum b E 1 L₁ hL₁).mp h₁
  obtain ⟨k₂, hk₂⟩ := (ch4_axis_energy_spectrum b E 2 L₂ hL₂).mp h₂
  refine ⟨k₁, k₂, hk₁, hk₂, ?_⟩
  have h := (freeMassShell_iff b p E).mp hs
  change E 0 * E 0 + E 1 * E 1 + E 2 * E 2 =
    b.lightSpeed^2 * normSquared p + b.massParameter^2 at h
  rw [← hk₁, ← hk₂]
  nlinarith [h]

/-- 実の残余エネルギー成分が存在するための必要条件。 -/
theorem ch4_shell_internal_bound (b : ModelParameters) (p E : Vec3)
    (hs : onFreeMassShell b p E) :
    (E 1)^2 + (E 2)^2 ≤ b.lightSpeed^2 * normSquared p + b.massParameter^2 := by
  have h := (freeMassShell_iff b p E).mp hs
  change E 0 * E 0 + E 1 * E 1 + E 2 * E 2 =
    b.lightSpeed^2 * normSquared p + b.massParameter^2 at h
  nlinarith [sq_nonneg (E 0)]

/-! ## 4.3　有限周期格子と原始根
N+1 個の格子点を Fin (N+1) として表す。これにより空格子を除く。
非可換性を主張する場合は N+1≥2 を要求する。
-/

def ch4Root (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n+1 : ℕ) : ℂ))

theorem ch4_root_primitive (n : ℕ) : IsPrimitiveRoot (ch4Root n) (n+1) := by
  exact Complex.isPrimitiveRoot_exp (n+1) (by omega)

theorem ch4_root_pow (n : ℕ) : ch4Root n ^ (n+1) = 1 := (ch4_root_primitive n).pow_eq_one

theorem ch4_root_norm (n : ℕ) : ‖ch4Root n‖ = 1 := by
  exact (ch4_root_primitive n).norm'_eq_one (by omega)

theorem ch4_root_powers_injective (n : ℕ) :
    Function.Injective (fun j : Fin (n+1) => ch4Root n ^ j.val) := by
  intro j k h
  exact Fin.ext ((ch4_root_primitive n).pow_inj j.isLt k.isLt h)

theorem ch4_root_ne_one (n : ℕ) (hn : 1 ≤ n) : ch4Root n ≠ 1 := by
  intro h
  let j : Fin (n+1) := ⟨1, by omega⟩
  let k : Fin (n+1) := ⟨0, by omega⟩
  have he : ch4Root n ^ j.val = ch4Root n ^ k.val := by simp [h]
  have hval := congrArg Fin.val (ch4_root_powers_injective n he)
  change (1 : ℕ) = 0 at hval
  omega

/-- 巡回シフトの端点でも指標の関係は保存される。 -/
theorem ch4_rotate_power {n : ℕ} (r : ℂ) (hr : r^(n+1) = 1)
    (j : Fin (n+1)) : r^((finRotate (n+1)) j).val = r * r^j.val := by
  rcases j with ⟨k, hk⟩
  by_cases h : k < n
  · rw [finRotate_of_lt h]
    change r^(k+1) = r * r^k
    rw [pow_succ, mul_comm]
  · have he : k = n := by omega
    subst k
    rw [finRotate_last']
    change r^0 = r * r^n
    rw [pow_zero, mul_comm r, ← pow_succ, hr]

/-! ## 4.4　有限Weyl対の具体的構成
S は格子点の前向きシフトを引き戻す作用、D は指標の乗算。
したがって S D = ζ D S。物理的位置運動量とはまだ同定しない。
-/

def ch4Shift {n : ℕ} (u : TemporalAmplitude (Fin (n+1))) : TemporalAmplitude (Fin (n+1)) :=
  fun j => u ((finRotate (n+1)) j)

def ch4BackShift {n : ℕ} (u : TemporalAmplitude (Fin (n+1))) : TemporalAmplitude (Fin (n+1)) :=
  fun j => u ((finRotate (n+1)).symm j)

def ch4Modulate {n : ℕ} (r : ℂ) (u : TemporalAmplitude (Fin (n+1))) :
    TemporalAmplitude (Fin (n+1)) := fun j => r^j.val * u j

theorem ch4_shift_back {n : ℕ} (u : TemporalAmplitude (Fin (n+1))) :
    ch4Shift (ch4BackShift u) = u := by
  funext j
  exact congrArg u ((finRotate (n+1)).symm_apply_apply j)

theorem ch4_back_shift {n : ℕ} (u : TemporalAmplitude (Fin (n+1))) :
    ch4BackShift (ch4Shift u) = u := by
  funext j
  exact congrArg u ((finRotate (n+1)).apply_symm_apply j)

theorem ch4_shift_inner {n : ℕ} (u v : TemporalAmplitude (Fin (n+1))) :
    temporalInner (ch4Shift u) (ch4Shift v) = temporalInner u v := by
  unfold temporalInner ch4Shift
  exact (finRotate (n+1)).bijective.sum_comp (fun j => star (u j) * v j)

theorem ch4_shift_weight {n : ℕ} (u : TemporalAmplitude (Fin (n+1))) :
    totalWeight (ch4Shift u) = totalWeight u := by
  unfold totalWeight bornWeight ch4Shift
  exact (finRotate (n+1)).bijective.sum_comp (fun j => ‖u j‖^2)

theorem ch4_modulate_weight {n : ℕ} (r : ℂ) (hr : ‖r‖ = 1)
    (u : TemporalAmplitude (Fin (n+1))) : totalWeight (ch4Modulate r u) = totalWeight u := by
  unfold totalWeight
  apply Finset.sum_congr rfl
  intro j _
  simp [bornWeight, ch4Modulate, norm_mul, norm_pow, hr]

theorem ch4_modulate_inner {n : ℕ} (r : ℂ) (hr : ‖r‖ = 1)
    (u v : TemporalAmplitude (Fin (n+1))) :
    temporalInner (ch4Modulate r u) (ch4Modulate r v) = temporalInner u v := by
  unfold temporalInner
  apply Finset.sum_congr rfl
  intro j _
  have hn : ‖r^j.val‖ = 1 := by rw [norm_pow, hr, one_pow]
  have hh : r^j.val * star (r^j.val) = 1 := by
    rw [ch2_mul_star_self, hn]
    norm_num
  simp only [ch4Modulate, star_mul]
  calc
    _ = (r^j.val * star (r^j.val)) * (star (u j) * v j) := by ring
    _ = _ := by rw [hh, one_mul]

theorem ch4_weyl {n : ℕ} (r : ℂ) (hr : r^(n+1) = 1)
    (u : TemporalAmplitude (Fin (n+1))) :
    ch4Shift (ch4Modulate r u) = fun j => r * ch4Modulate r (ch4Shift u) j := by
  funext j
  simp only [ch4Shift, ch4Modulate, ch4_rotate_power r hr, mul_assoc]

theorem ch4_root_weyl (n : ℕ) (u : TemporalAmplitude (Fin (n+1))) :
    ch4Shift (ch4Modulate (ch4Root n) u) =
      fun j => ch4Root n * ch4Modulate (ch4Root n) (ch4Shift u) j :=
  ch4_weyl (ch4Root n) (ch4_root_pow n) u

/-- シフトと位相乗算が実際に非可換であることを、定数モードで検査する。 -/
theorem ch4_root_noncommute (n : ℕ) (hn : 1 ≤ n) :
    ∃ u : TemporalAmplitude (Fin (n+1)),
      ch4Shift (ch4Modulate (ch4Root n) u) ≠ ch4Modulate (ch4Root n) (ch4Shift u) := by
  refine ⟨fun _ => 1, ?_⟩
  intro h
  have he := congrFun ((ch4_root_weyl n (fun _ => 1)).symm.trans h) (0 : Fin (n+1))
  have hroot : ch4Root n = 1 := by simpa [ch4Modulate, ch4Shift] using he
  exact ch4_root_ne_one n hn hroot

/-- 一方向のシフトの線形写像版。 -/
def ch4ShiftLinear (n : ℕ) : TemporalAmplitude (Fin (n+1)) →ₗ[ℂ] TemporalAmplitude (Fin (n+1)) where
  toFun := ch4Shift
  map_add' := by intro u v; rfl
  map_smul' := by intro c u; rfl

/-- 一方向の位相乗算の線形写像版。 -/
def ch4ModulateLinear (n : ℕ) (r : ℂ) :
    TemporalAmplitude (Fin (n+1)) →ₗ[ℂ] TemporalAmplitude (Fin (n+1)) where
  toFun := ch4Modulate r
  map_add' := by
    intro u v
    funext j
    change r^j.val * (u j + v j) = r^j.val * u j + r^j.val * v j
    ring
  map_smul' := by
    intro c u
    funext j
    change r^j.val * (c * u j) = c * (r^j.val * u j)
    ring

/-! ## 4.5　最近接差分と内部モードのスペクトル
有限周期格子の最近接差分を候補として採用する。符号は正の負ラプラシアン。
-/

def ch4Mode {n : ℕ} (r : ℂ) : TemporalAmplitude (Fin (n+1)) := fun j => r^j.val

theorem ch4_mode_zero {n : ℕ} (r : ℂ) : ch4Mode (n:=n) r 0 = 1 := by simp [ch4Mode]

theorem ch4_mode_ne_zero {n : ℕ} (r : ℂ) : ch4Mode (n:=n) r ≠ 0 := by
  intro h
  have he := congrFun h (0 : Fin (n+1))
  simpa [ch4Mode] using he

theorem ch4_mode_shift {n : ℕ} (r : ℂ) (hr : r^(n+1) = 1) (j : Fin (n+1)) :
    ch4Shift (ch4Mode r) j = r * ch4Mode r j := ch4_rotate_power r hr j

theorem ch4_mode_back {n : ℕ} (r : ℂ) (hr : r^(n+1) = 1) (hr0 : r ≠ 0)
    (j : Fin (n+1)) : ch4BackShift (ch4Mode r) j = r⁻¹ * ch4Mode r j := by
  have h := ch4_mode_shift r hr ((finRotate (n+1)).symm j)
  change ch4Mode r ((finRotate (n+1)) ((finRotate (n+1)).symm j)) =
    r * ch4Mode r ((finRotate (n+1)).symm j) at h
  rw [(finRotate (n+1)).apply_symm_apply] at h
  change ch4Mode r ((finRotate (n+1)).symm j) = r⁻¹ * ch4Mode r j
  rw [h, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]

def ch4Laplacian {n : ℕ} (a : ℝ) (u : TemporalAmplitude (Fin (n+1))) :
    TemporalAmplitude (Fin (n+1)) :=
  fun j => (2 * u j - ch4Shift u j - ch4BackShift u j) / ((a : ℂ)^2)

def ch4LaplacianSymbol (a : ℝ) (r : ℂ) : ℂ := (2 - r - r⁻¹) / ((a : ℂ)^2)

theorem ch4_laplacian_mode {n : ℕ} (a : ℝ) (r : ℂ) (hr : r^(n+1) = 1)
    (hr0 : r ≠ 0) (j : Fin (n+1)) :
    ch4Laplacian a (ch4Mode r) j = ch4LaplacianSymbol a r * ch4Mode r j := by
  rw [ch4Laplacian, ch4_mode_shift r hr, ch4_mode_back r hr hr0, ch4LaplacianSymbol]
  ring

/-- 単位円上では r⁻¹=conj r。 -/
theorem ch4_unit_inverse (r : ℂ) (hr : ‖r‖ = 1) : r⁻¹ = star r := by
  have h0 : r ≠ 0 := by
    intro h
    rw [h, norm_zero] at hr
    norm_num at hr
  have h : r * star r = 1 := by rw [ch2_mul_star_self, hr]; norm_num
  calc
    r⁻¹ = r⁻¹ * (r * star r) := by rw [h, mul_one]
    _ = star r := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- 差分の固有値は |1-r|²/a²。有限格子における非負性を保証する。 -/
theorem ch4_laplacian_symbol_real (a : ℝ) (r : ℂ) (hr : ‖r‖ = 1) :
    ch4LaplacianSymbol a r = ((‖1-r‖^2 / a^2 : ℝ) : ℂ) := by
  have h : r * star r = 1 := by rw [ch2_mul_star_self, hr]; norm_num
  have hnum : (2 : ℂ) - r - r⁻¹ = ((‖1-r‖^2 : ℝ) : ℂ) := by
    rw [ch4_unit_inverse r hr, ← ch2_mul_star_self (1-r)]
    simp only [star_sub, star_one]
    calc
      _ = 1 - star r - r + 1 := by ring
      _ = 1 - star r - r + r * star r := by rw [h]
      _ = (1-r)*(1-star r) := by ring
  unfold ch4LaplacianSymbol
  rw [hnum]
  push_cast <;> rfl

theorem ch4_laplacian_symbol_nonneg (a : ℝ) (r : ℂ) (hr : ‖r‖ = 1) :
    0 ≤ (ch4LaplacianSymbol a r).re := by
  rw [ch4_laplacian_symbol_real a r hr, Complex.ofReal_re]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Fourier 型の有限モードは原始根の冪で構成する。 -/
def ch4FourierMode (n : ℕ) (k : Fin (n+1)) : TemporalAmplitude (Fin (n+1)) :=
  ch4Mode (ch4Root n ^ k.val)

theorem ch4_fourier_root_pow (n : ℕ) (k : Fin (n+1)) :
    (ch4Root n ^ k.val) ^ (n+1) = 1 := by
  rw [← pow_mul, Nat.mul_comm k.val (n+1), pow_mul, ch4_root_pow, one_pow]

theorem ch4_fourier_root_norm (n : ℕ) (k : Fin (n+1)) : ‖ch4Root n ^ k.val‖ = 1 := by
  rw [norm_pow, ch4_root_norm, one_pow]

theorem ch4_fourier_eigen (n : ℕ) (a : ℝ) (k j : Fin (n+1)) :
    ch4Laplacian a (ch4FourierMode n k) j =
      ch4LaplacianSymbol a (ch4Root n ^ k.val) * ch4FourierMode n k j := by
  have hn := ch4_fourier_root_norm n k
  have h0 : ch4Root n ^ k.val ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  exact ch4_laplacian_mode a _ (ch4_fourier_root_pow n k) h0 j

theorem ch4_fourier_symbol_nonneg (n : ℕ) (a : ℝ) (k : Fin (n+1)) :
    0 ≤ (ch4LaplacianSymbol a (ch4Root n ^ k.val)).re :=
  ch4_laplacian_symbol_nonneg a _ (ch4_fourier_root_norm n k)

/-- 離散ラプラシアンと通常の波数表示との厳密な対応。
    θ は有限格子の一ステップの位相であり、連続極限そのものではない。 -/
theorem ch4_phase_re (θ : ℝ) : (phase θ).re = Real.cos θ := by
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem ch4_phase_distance_sq (θ : ℝ) : ‖1 - phase θ‖^2 = 2 - 2 * Real.cos θ := by
  have h := Complex.sq_norm (phase θ)
  rw [phase_norm, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  rw [← ch4_phase_re θ]
  nlinarith [h]

theorem ch4_laplacian_symbol_cos (a θ : ℝ) :
    ch4LaplacianSymbol a (phase θ) = (( (2 - 2 * Real.cos θ) / a^2 : ℝ) : ℂ) := by
  rw [ch4_laplacian_symbol_real a (phase θ) (phase_norm θ), ch4_phase_distance_sq]

theorem ch4_laplacian_symbol_sine (a θ : ℝ) :
    ch4LaplacianSymbol a (phase θ) = ((4 * (Real.sin (θ/2))^2 / a^2 : ℝ) : ℂ) := by
  rw [ch4_laplacian_symbol_cos]
  have hc := Real.cos_two_mul (θ/2)
  rw [show 2 * (θ/2) = θ by ring] at hc
  have hs := Real.sin_sq_add_cos_sq (θ/2)
  have he : 2 - 2 * Real.cos θ = 4 * (Real.sin (θ/2))^2 := by
    nlinarith [hc, hs]
  rw [he]

/-- 原始根の冪と実数の位相表現を接続する。 -/
theorem ch4_root_as_phase (n : ℕ) :
    ch4Root n = phase (2 * Real.pi / ((n+1 : ℕ) : ℝ)) := by
  unfold ch4Root phase
  apply congrArg Complex.exp
  push_cast <;> ring

theorem ch4_phase_nat_pow (θ : ℝ) (k : ℕ) :
    phase θ ^ k = phase ((k : ℝ) * θ) := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    rw [pow_succ, ih, ← phase_add]
    apply congrArg phase
    push_cast <;> ring

/-- 有限周期最近接差分の固有値の正弦表示（N=n+1）。 -/
theorem ch4_fourier_symbol_sine (n : ℕ) (a : ℝ) (k : Fin (n+1)) :
    ch4LaplacianSymbol a (ch4Root n ^ k.val) =
      ((4 * (Real.sin (Real.pi * (k.val : ℝ) / ((n+1 : ℕ) : ℝ)))^2 / a^2 : ℝ) : ℂ) := by
  rw [ch4_root_as_phase, ch4_phase_nat_pow, ch4_laplacian_symbol_sine]
  have he : ((k.val : ℝ) * (2 * Real.pi / ((n+1 : ℕ) : ℝ))) / 2 =
      Real.pi * (k.val : ℝ) / ((n+1 : ℕ) : ℝ) := by ring
  rw [he]

/-! ## 4.6　多方向の有限格子と状態容量
格子次元 d と状態数 (n+1)^d を区別する。これは内部時間格子であって、
空間の量子格子を採用したものではない。
-/

abbrev Ch4Grid (d n : ℕ) := Fin d → Fin (n+1)

theorem ch4_grid_card (d n : ℕ) : Fintype.card (Ch4Grid d n) = (n+1)^d := by
  simp [Ch4Grid, Fintype.card_fun]

theorem ch4_grid_finrank (d n : ℕ) :
    Module.finrank ℂ (TemporalAmplitude (Ch4Grid d n)) = (n+1)^d := by
  simp [TemporalAmplitude, ch4_grid_card]

def ch4GridMove {d n : ℕ} (a : Fin d) (j : Ch4Grid d n) : Ch4Grid d n :=
  fun b => if b = a then (finRotate (n+1)) (j b) else j b

def ch4GridShift {d n : ℕ} (a : Fin d) (u : TemporalAmplitude (Ch4Grid d n)) :
    TemporalAmplitude (Ch4Grid d n) := fun j => u (ch4GridMove a j)

def ch4GridModulate {d n : ℕ} (r : ℂ) (a : Fin d) (u : TemporalAmplitude (Ch4Grid d n)) :
    TemporalAmplitude (Ch4Grid d n) := fun j => r^(j a).val * u j

theorem ch4_grid_weyl {d n : ℕ}
    (r : ℂ) (hr : r^(n+1) = 1) (a b : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch4GridShift a (ch4GridModulate r b u) =
      fun j => (if a=b then r else 1) *
        ch4GridModulate r b (ch4GridShift a u) j := by
  funext j
  by_cases h : a = b
  · subst b
    have hm :
        ch4GridMove a j a = (finRotate (n+1)) (j a) := by
      unfold ch4GridMove
      exact if_pos rfl
    change
      r^(ch4GridMove a j a).val * u (ch4GridMove a j) =
        (if a = a then r else 1) *
          (r^(j a).val * u (ch4GridMove a j))
    rw [hm, ch4_rotate_power r hr, if_pos rfl]
    exact mul_assoc _ _ _
  · have hm : ch4GridMove a j b = j b := by
      unfold ch4GridMove
      exact if_neg (Ne.symm h)
    change
      r^(ch4GridMove a j b).val * u (ch4GridMove a j) =
        (if a = b then r else 1) *
          (r^(j b).val * u (ch4GridMove a j))
    rw [hm, if_neg h, one_mul]

theorem ch4_grid_modulate_commute {d n : ℕ} (r : ℂ) (a b : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch4GridModulate r a (ch4GridModulate r b u) =
      ch4GridModulate r b (ch4GridModulate r a u) := by
  funext j
  simp only [ch4GridModulate]
  ring

theorem ch4_grid_move_commute {d n : ℕ}
    (a b : Fin d) (j : Ch4Grid d n) :
    ch4GridMove a (ch4GridMove b j) =
      ch4GridMove b (ch4GridMove a j) := by
  funext c
  simp only [ch4GridMove]
  split_ifs <;> rfl

theorem ch4_grid_shift_commute {d n : ℕ} (a b : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch4GridShift a (ch4GridShift b u) = ch4GridShift b (ch4GridShift a u) := by
  funext j
  exact congrArg u (ch4_grid_move_commute b a j)

/-- 第三章の容量障害を二方向格子の状態空間に適用する。 -/
theorem ch4_two_grid_capacity_obstruction (n : ℕ) (hn : 1 ≤ n) :
    ¬ (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid 2 n)) := by
  rw [ch4_grid_finrank]
  exact ch3_square_capacity_insufficient (n+1) (by omega)

theorem ch4_three_grid_capacity (n : ℕ) :
    Module.finrank ℂ (TemporalAmplitude (Ch4Grid 3 n)) = (n+1)^3 :=
  ch4_grid_finrank 3 n

/-! ## 4.7　物理的同定の未決の仕様と本章の統合
以下の Prop は証明済みの物理命題ではない。
連続極限は格子の埋め込み・位相・収束・観測量の指定が別途必要である。
-/

/-- 周期化しない方向と周期化する方向を指定する条件。 -/
def Ch4SelectedPeriods (b : ModelParameters) (E : Vec3) (periodic : Set (Fin 3))
    (L : Fin 3 → ℝ) : Prop := ∀ j ∈ periodic, 0 < L j ∧ Ch4AxisPeriodic b E j (L j)

theorem ch4_selected_periods_spectrum (b : ModelParameters) (E : Vec3)
    (periodic : Set (Fin 3)) (L : Fin 3 → ℝ) (h : Ch4SelectedPeriods b E periodic L)
    (j : Fin 3) (hj : j ∈ periodic) :
    ∃ k : ℤ, E j = 2 * Real.pi * b.hbar * (k : ℝ) / L j :=
  (ch4_axis_energy_spectrum b E j (L j) (h j hj).1).mp (h j hj).2

/-- 実装された変換が候補の時間並進と一致するかを判定する仕様。
    実装の存在・物理性・局所性は別問題。 -/
def Ch4TranslationIdentification {I : Type} (b : ModelParameters) (E : I → EnergyVector)
    (actual : Vec3 → TemporalAmplitude I → TemporalAmplitude I) : Prop :=
  ∀ d u, actual d u = temporalRotate b E d u

/-- 物理的な観測エネルギー候補との一致の仕様。
    時計の構成・正エネルギー枝は第五・第六章で検査する。 -/
def Ch4GeneratorIdentification {I : Type} (E : I → EnergyVector) (d : Vec3)
    (actual : TemporalAmplitude I → TemporalAmplitude I) : Prop :=
  ∀ u, actual u = ch4DirectionalEnergy E d u

/-- 本章の肯定的結果。有限周期候補の構成であり、物理的な時計や空間量子化ではない。 -/
theorem ch04_temporal_certificate (b : ModelParameters) (n : ℕ) (hn : 1 ≤ n) :
    (∀ e L : ℝ, 0 < L → (Ch4PeriodicMode b e L ↔
      ∃ k : ℤ, e = 2 * Real.pi * b.hbar * (k : ℝ) / L)) ∧
    IsPrimitiveRoot (ch4Root n) (n+1) ∧
    (∀ u : TemporalAmplitude (Fin (n+1)),
      ch4Shift (ch4Modulate (ch4Root n) u) =
        fun j => ch4Root n * ch4Modulate (ch4Root n) (ch4Shift u) j) ∧
    (∀ a : ℝ, ∀ k : Fin (n+1), 0 ≤ (ch4LaplacianSymbol a (ch4Root n ^ k.val)).re) ∧
    (¬ (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid 2 n))) := by
  exact ⟨ch4_periodic_energy_spectrum b, ch4_root_primitive n, ch4_root_weyl n,
    ch4_fourier_symbol_nonneg n, ch4_two_grid_capacity_obstruction n hn⟩

/-! ## 4.8　公理依存監査
独自公理・証明穴を導入しない。定理の型に現れる物理的入力も別途監査する。
以下は実行時の監査命令であり、実コンパイル結果ではない。
-/

#print axioms ch4_rotate_inverse
#print axioms ch4_directional_continuous
#print axioms ch4_rotate_direction_deriv
#print axioms ch4_phase_eq_one_iff
#print axioms ch4_periodic_quantization
#print axioms ch4_periodic_energy_spectrum
#print axioms ch4_axis_energy_spectrum
#print axioms ch4_shell_two_periods
#print axioms ch4_shell_internal_bound
#print axioms ch4_root_primitive
#print axioms ch4_root_powers_injective
#print axioms ch4_rotate_power
#print axioms ch4_shift_inner
#print axioms ch4_modulate_inner
#print axioms ch4_root_weyl
#print axioms ch4_root_noncommute
#print axioms ch4_laplacian_mode
#print axioms ch4_laplacian_symbol_real
#print axioms ch4_fourier_eigen
#print axioms ch4_fourier_symbol_nonneg
#print axioms ch4_laplacian_symbol_sine
#print axioms ch4_fourier_symbol_sine
#print axioms ch4_grid_weyl
#print axioms ch4_grid_finrank
#print axioms ch4_two_grid_capacity_obstruction
#print axioms ch4_three_grid_capacity
#print axioms ch04_temporal_certificate

end TemporalReconstruction
