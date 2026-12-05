module

public import PhaseSpace.Ch12_FreeWavepacket

/-!
# 第四部　量子力学の力学的再構成
# 第十三章　境界条件・束縛状態・散乱・離散スペクトル

Lean 4.37.0-rc1 / Mathlib を想定。実コンパイル未確認。
第1〜12章の時間側有限振幅・保存則・条件付き時計を継承する。

L1. 周期境界と Dirichlet 境界は異なる比較条件であり、基礎構造から
    どちらかが必然的に選ばれるとは仮定しない。
L2. 有限格子上の負エネルギー固有状態を構成する。有限系では全状態が
    正規化可能なので、無限空間での束縛の存在とは区別する。
L3. 散乱は有限の入出力チャネル間の線形写像として検査する。
    ユニタリ性、質量殻、全共役量の保存は独立の条件である。
    漸近波動作用素、断面積、実空間の境界・ポテンシャルの同定は未証明。
L4. 時計は特定方向に固定しない。有限固有状態の定常性は条件付き読みで
    定義し、全体系の外部時間発展を追加しない。

実行：lake build +PhaseSpace.Ch13_BoundStatesScattering
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter

namespace TemporalReconstruction

/-! ## 13.1　周期境界と波数の離散化 -/

def ch13PeriodicWave (k : ℝ) : ℝ → ℂ := fun x => phase (k*x)

def Ch13Periodic (f : ℝ → ℂ) (L : ℝ) : Prop := ∀ x, f (x+L) = f x

theorem ch13_periodic_iff_phase (k L : ℝ) :
    Ch13Periodic (ch13PeriodicWave k) L ↔ phase (k*L) = 1 := by
  constructor
  · intro h
    have he := h 0
    simpa [ch13PeriodicWave, phase] using he
  · intro h x
    unfold ch13PeriodicWave
    rw [mul_add, phase_add, h, mul_one]

theorem ch13_periodic_quantization (k L : ℝ) (hL : 0 < L) :
    Ch13Periodic (ch13PeriodicWave k) L ↔
      ∃ j : ℤ, k = 2*Real.pi*(j : ℝ)/L := by
  rw [ch13_periodic_iff_phase, ch4_phase_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, (eq_div_iff (ne_of_gt hL)).mpr ?_⟩
    linarith [hj]
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have he := (eq_div_iff (ne_of_gt hL)).mp hj
    linarith [he]

/-- 第11章の有限周期格子エネルギーを実数の正弦式で書く。 -/
theorem ch13_periodic_grid_energy (b : ModelParameters) (m a : ℝ)
    (n : ℕ) (j : Fin (n+1)) :
    ch11GridSpectrum b m a n j =
      b.hbar^2/(2*m) * (4*(Real.sin (Real.pi*(j.val : ℝ)/((n+1 : ℕ) : ℝ)))^2/a^2) := by
  unfold ch11GridSpectrum
  rw [ch4_fourier_symbol_sine, Complex.ofReal_re]

/-! ## 13.2　Dirichlet 境界と有限差分の正弦モード
端点 0,L の振幅が零になる比較模型。正弦族内での量子化を示す。
一般の微分作用素の全固有基底・自己共役性は主張しない。 -/

def ch13SineWave (k : ℝ) : ℝ → ℝ := fun x => Real.sin (k*x)

def Ch13Dirichlet (f : ℝ → ℝ) (L : ℝ) : Prop := f 0 = 0 ∧ f L = 0

theorem ch13_dirichlet_quantization (k L : ℝ) (hL : 0 < L) :
    Ch13Dirichlet (ch13SineWave k) L ↔ ∃ j : ℤ, k = (j : ℝ)*Real.pi/L := by
  constructor
  · intro h
    have hz : Real.sin (k*L) = 0 := h.2
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hz
    exact ⟨j, (eq_div_iff (ne_of_gt hL)).mpr hj.symm⟩
  · rintro ⟨j, hj⟩
    constructor
    · simp [ch13SineWave]
    · change Real.sin (k*L) = 0
      exact Real.sin_eq_zero_iff.mpr ⟨j, ((eq_div_iff (ne_of_gt hL)).mp hj).symm⟩

def ch13DirichletK (L : ℝ) (j : ℕ) : ℝ := (j : ℝ)*Real.pi/L

def ch13DirichletEnergy (b : ModelParameters) (m L : ℝ) (j : ℕ) : ℝ :=
  b.hbar^2*(ch13DirichletK L j)^2/(2*m)

theorem ch13_dirichlet_boundary (L : ℝ) (hL : 0 < L) (j : ℕ) :
    Ch13Dirichlet (ch13SineWave (ch13DirichletK L j)) L := by
  apply (ch13_dirichlet_quantization _ L hL).mpr
  refine ⟨(j : ℤ), ?_⟩
  simp [ch13DirichletK]

theorem ch13_dirichlet_energy_formula (b : ModelParameters) (m L : ℝ) (j : ℕ) :
    ch13DirichletEnergy b m L j = b.hbar^2*Real.pi^2*(j : ℝ)^2/(2*m*L^2) := by
  unfold ch13DirichletEnergy ch13DirichletK
  by_cases hm : m = 0
  · simp [hm]
  by_cases hL : L = 0
  · simp [hL]
  field_simp [hm, hL] <;> ring

theorem ch13_dirichlet_energy_pos (b : ModelParameters) (m L : ℝ)
    (hm : 0 < m) (hL : 0 < L) (j : ℕ) (hj : 0 < j) :
    0 < ch13DirichletEnergy b m L j := by
  unfold ch13DirichletEnergy ch13DirichletK
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hh := b.hbar_pos
  have hp := Real.pi_pos
  positivity

/-- 端点間の格子点に対する中央差分。引数 x はここでは実数の比較座標。
    有限区間の内部格子点に制限して使う。 -/
def ch13LineDifference (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2*f x-f (x+a)-f (x-a))/a^2

theorem ch13_sine_difference (a k x : ℝ) :
    ch13LineDifference a (ch13SineWave k) x =
      ((2-2*Real.cos (k*a))/a^2)*ch13SineWave k x := by
  unfold ch13LineDifference ch13SineWave
  rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
  ring

/-- 有限区間の格子幅でも正弦モードの記号は sinc の連続拡張と一致する。 -/
theorem ch13_sine_symbol (a k : ℝ) (ha : a ≠ 0) :
    (2-2*Real.cos (k*a))/a^2 = ch10SymbolExtended a k := by
  have h := congrArg Complex.re (ch10_symbol_ch4 a k ha)
  rw [ch4_laplacian_symbol_cos] at h
  simp only [Complex.ofReal_re] at h
  rw [mul_comm k a]
  exact h

theorem ch13_dirichlet_difference_eigen (a L : ℝ) (ha : a ≠ 0) (j : ℕ) (x : ℝ) :
    ch13LineDifference a (ch13SineWave (ch13DirichletK L j)) x =
      ch10SymbolExtended a (ch13DirichletK L j) * ch13SineWave (ch13DirichletK L j) x := by
  rw [ch13_sine_difference, ch13_sine_symbol a _ ha]

theorem ch13_dirichlet_symbol_limit (L : ℝ) (j : ℕ) :
    Tendsto (fun a => ch10SymbolExtended a (ch13DirichletK L j))
      (𝓝 0) (𝓝 ((ch13DirichletK L j)^2)) := ch10_symbol_limit _

/-- 正の整数モードは恒等的な零関数ではない。 -/
theorem ch13_dirichlet_nonzero (L : ℝ) (hL : 0 < L) (j : ℕ) (hj : 0 < j) :
    ∃ x : ℝ, ch13SineWave (ch13DirichletK L j) x ≠ 0 := by
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hk : 0 < ch13DirichletK L j := by
    unfold ch13DirichletK
    exact div_pos (mul_pos hj' Real.pi_pos) hL
  refine ⟨Real.pi/(2*ch13DirichletK L j), ?_⟩
  unfold ch13SineWave
  rw [show ch13DirichletK L j*(Real.pi/(2*ch13DirichletK L j)) = Real.pi/2 by
    field_simp [ne_of_gt hk] <;> ring]
  rw [Real.sin_pi_div_two]
  norm_num

/-- 正弦関数の二階微分。比較用の連続 Dirichlet 固有関数の方程式。 -/
theorem ch13_sine_deriv (k x : ℝ) :
    HasDerivAt (ch13SineWave k) (k*Real.cos (k*x)) x := by
  have hd : HasDerivAt (fun t : ℝ => k*t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h := (Real.hasDerivAt_sin (k*x)).comp x hd
  convert h using 1 <;> first | rfl | (funext t; rfl) | ring

theorem ch13_sine_second_deriv (k x : ℝ) :
    deriv (deriv (ch13SineWave k)) x = -k^2*ch13SineWave k x := by
  have he : deriv (ch13SineWave k) = fun t => k*Real.cos (k*t) := by
    funext t
    exact (ch13_sine_deriv k t).deriv
  rw [he]
  have hd : HasDerivAt (fun t : ℝ => k*t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h := ((Real.hasDerivAt_cos (k*x)).comp x hd).const_mul k
  have hs : HasDerivAt (fun t : ℝ => k*Real.cos (k*t)) (-k^2*ch13SineWave k x) x := by
    convert h using 1 <;> first | rfl | (funext t; rfl) | (unfold ch13SineWave; ring)
  exact hs.deriv

theorem ch13_dirichlet_continuous_eigen (b : ModelParameters) (m L : ℝ) (j : ℕ) (x : ℝ) :
    -(b.hbar^2/(2*m))*deriv (deriv (ch13SineWave (ch13DirichletK L j))) x =
      ch13DirichletEnergy b m L j * ch13SineWave (ch13DirichletK L j) x := by
  rw [ch13_sine_second_deriv]
  unfold ch13DirichletEnergy
  ring

/-! ## 13.3　有限固有状態と定常性
任意の行列 H と実数固有値 eig。H の自己共役性や完全固有基底を仮定なしに
結論しない。固有状態の条件付き位相発展だけを検査する。 -/

def Ch13Eigen {I : Type} [Fintype I] (H : Ch2Matrix I) (eig : ℝ)
    (u : TemporalAmplitude I) : Prop :=
  ∀ i, ch5Apply H u i = (eig : ℂ)*u i

def ch13Stationary {I : Type} (b : ModelParameters) (eig τ : ℝ)
    (u : TemporalAmplitude I) : TemporalAmplitude I :=
  ch6SystemAmplitude b (fun _ => eig) τ u

theorem ch13_stationary_phase {I : Type} (b : ModelParameters) (eig τ : ℝ)
    (u : TemporalAmplitude I) :
    ch13Stationary b eig τ u = fun i => phase (τ*(-eig/b.hbar))*u i := by
  funext i
  unfold ch13Stationary ch6SystemAmplitude
  ring

theorem ch13_stationary_density {I : Type} (b : ModelParameters) (eig τ : ℝ)
    (u : TemporalAmplitude I) : ch2Outer (ch13Stationary b eig τ u) = ch2Outer u := by
  rw [ch13_stationary_phase]
  exact ch6_globalPhase_outer _ (phase_norm _) _

theorem ch13_stationary_weight {I : Type} [Fintype I] (b : ModelParameters)
    (eig τ : ℝ) (u : TemporalAmplitude I) : totalWeight (ch13Stationary b eig τ u) = totalWeight u :=
  ch6_system_weight b _ τ u

theorem ch13_stationary_eigen {I : Type} [Fintype I] (b : ModelParameters)
    (H : Ch2Matrix I) (eig τ : ℝ) (u : TemporalAmplitude I) (hu : Ch13Eigen H eig u) :
    Ch13Eigen H eig (ch13Stationary b eig τ u) := by
  intro i
  rw [ch13_stationary_phase]
  let g := phase (τ*(-eig/b.hbar))
  change (∑ j, H i j*(g*u j)) = (eig : ℂ)*(g*u i)
  calc
    _ = g * (∑ j, H i j*u j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      change g * ch5Apply H u i = _
      rw [hu i]
      ring

theorem ch13_stationary_schrodinger {I : Type} [Fintype I] (b : ModelParameters)
    (H : Ch2Matrix I) (eig τ : ℝ) (u : TemporalAmplitude I) (hu : Ch13Eigen H eig u) (i : I) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t => ch13Stationary b eig t u i) τ =
      ch5Apply H (ch13Stationary b eig τ u) i := by
  rw [ch13_stationary_eigen b H eig τ u hu i]
  exact ch6_system_schrodinger b (fun _ => eig) u i τ

theorem ch13_stationary_relational {I : Type} [Fintype I] (b : ModelParameters)
    (eig Q τ : ℝ) (k : I → ℝ) (hc : Ch6Complementary (fun _ => eig) k Q)
    (u : TemporalAmplitude I) : ch2Outer (ch6Conditional b k τ u) = ch2Outer u := by
  rw [ch6_conditional_density b (fun _ => eig) k Q τ hc u]
  exact ch13_stationary_density b eig τ u

/-! ## 13.4　有限格子の局在固有状態
二サイトの自由行列 12[[1,-1],[-1,1]] にサイト0のポテンシャル -7 を加える。
この数値は共通エネルギー単位での構成例であり、質量殻から導いた値ではない。
自由行列の二固有値 0,24 と比較して -4 の固有状態を構成する。
有限系の負固有値と無限空間の束縛状態の存在は同じではない。 -/

def ch13FreeTwo : Ch2Matrix (Fin 2) := fun i j => if i = j then 12 else -12

def ch13WellTwo : Ch2Matrix (Fin 2) := fun i j =>
  if i = 0 then (if j = 0 then 5 else -12) else (if j = 0 then -12 else 12)

def ch13Even : TemporalAmplitude (Fin 2) := fun _ => 1

def ch13Odd : TemporalAmplitude (Fin 2) := fun i => if i = 0 then 1 else -1

def ch13Bound : TemporalAmplitude (Fin 2) := ch9X ch5Output

theorem ch13_free_even : Ch13Eigen ch13FreeTwo 0 ch13Even := by
  intro i
  fin_cases i <;> norm_num [ch5Apply, ch13FreeTwo, ch13Even, Fin.sum_univ_two]

theorem ch13_free_odd : Ch13Eigen ch13FreeTwo 24 ch13Odd := by
  intro i
  fin_cases i <;> norm_num [ch5Apply, ch13FreeTwo, ch13Odd, Fin.sum_univ_two]

/-- 二サイト自由行列の二次形式は 12 |u0-u1|²。 -/
theorem ch13_free_quadratic (u : TemporalAmplitude (Fin 2)) :
    ch2Quadratic ch13FreeTwo u = (12 : ℂ)*((‖u 0-u 1‖^2 : ℝ) : ℂ) := by
  rw [← ch2_mul_star_self]
  norm_num [ch2Quadratic, ch13FreeTwo, Fin.sum_univ_two, star_sub] <;> ring

theorem ch13_free_nonneg
    (u : TemporalAmplitude (Fin 2)) :
    0 ≤ (ch2Quadratic ch13FreeTwo u).re := by
  rw [ch13_free_quadratic]
  rw [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem ch13_bound_zero : ch13Bound 0 = ((4/5 : ℝ) : ℂ) := by
  change ch9X ch5Output 0 = _
  rw [show ch9X ch5Output 0 = ch5Output 1 by simp [ch9X], ch5_output_one]

theorem ch13_bound_one : ch13Bound 1 = ((3/5 : ℝ) : ℂ) := by
  change ch9X ch5Output 1 = _
  rw [show ch9X ch5Output 1 = ch5Output 0 by norm_num [ch9X], ch5_output_zero]

theorem ch13_bound_normalized : IsNormalized ch13Bound := by
  change totalWeight (ch9X ch5Output) = 1
  rw [ch9_x_weight, ch5_output_weight]

theorem ch13_bound_eigen : Ch13Eigen ch13WellTwo (-4) ch13Bound := by
  intro i
  fin_cases i <;>
    norm_num [ch5Apply, ch13WellTwo, Fin.sum_univ_two, ch13_bound_zero, ch13_bound_one] <;> ring

theorem ch13_bound_probabilities : bornWeight ch13Bound 0 = 16/25 ∧
    bornWeight ch13Bound 1 = 9/25 := by
  constructor
  · rw [bornWeight, ch13_bound_zero]
    norm_num [Complex.norm_real]
  · rw [bornWeight, ch13_bound_one]
    norm_num [Complex.norm_real]

theorem ch13_bound_localized : (1/2 : ℝ) < bornWeight ch13Bound 0 := by
  rw [ch13_bound_probabilities.1]
  norm_num

theorem ch13_bound_stationary (b : ModelParameters) (τ : ℝ) :
    ch2Outer (ch13Stationary b (-4) τ ch13Bound) = ch2Outer ch13Bound :=
  ch13_stationary_density b (-4) τ ch13Bound

/-! ## 13.5　有限チャネル散乱と保存則
振幅の入出力写像 S。全系の自由漸近チャネルの候補を比較する。
ユニタリ性は入力条件、選択則は保存則を実現する独立条件である。 -/

def Ch13Scattering {I : Type} [Fintype I] (S : Ch2Matrix I) (q : I → Vec3)
    (C : I → ℝ) : Prop :=
  Ch5InnerPreserving (ch5Apply S) ∧
  (∀ a : Fin 3, Ch5Selection (fun i => q i a) S) ∧ Ch5Selection C S

def ch13Transition {I : Type} (S : Ch2Matrix I) (i j : I) : ℝ := ‖S i j‖^2

theorem ch13_transition_nonneg {I : Type} (S : Ch2Matrix I) (i j : I) :
    0 ≤ ch13Transition S i j := sq_nonneg _

theorem ch13_transition_sum {I : Type} [Fintype I] (S : Ch2Matrix I)
    (hS : Ch5InnerPreserving (ch5Apply S)) (j : I) : ∑ i, ch13Transition S i j = 1 := by
  have h := ch5_innerPreserving_weight (ch5Apply S) hS (basisAmplitude j)
  have hb : totalWeight (basisAmplitude j) = 1 := basisAmplitude_normalized j
  rw [hb] at h
  unfold totalWeight bornWeight at h
  simp_rw [ch5_apply_basis] at h
  exact h

theorem ch13_transition_forbidden {I : Type} [Fintype I] (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ) (hS : Ch13Scattering S q C) (i j : I)
    (h : q i ≠ q j) : ch13Transition S i j = 0 := by
  have hz := ch5_vector_selection q S hS.2.1 i j h
  simp [ch13Transition, hz]

theorem ch13_scatter_constraint {I : Type} [Fintype I]
    (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ)
    (hS : Ch13Scattering S q C)
    (u : TemporalAmplitude I)
    (hu : ch5DiagonalAction C u = 0) :
    ch5DiagonalAction C (ch5Apply S u) = 0 := by
  rw [ch5_selection_commutes C S hS.2.2 u, hu]
  funext i
  change (∑ j, S i j * (0 : ℂ)) = 0
  simp

theorem ch13_scatter_normalized {I : Type} [Fintype I] (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ) (hS : Ch13Scattering S q C) (u : TemporalAmplitude I)
    (hu : IsNormalized u) : IsNormalized (ch5Apply S u) := by
  change totalWeight (ch5Apply S u) = 1
  rw [ch5_innerPreserving_weight _ hS.1]
  exact hu

theorem ch13_scatter_charge {I : Type} [Fintype I] (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ) (hS : Ch13Scattering S q C) (u : TemporalAmplitude I)
    (a : Fin 3) : ch5Expectation (fun i => q i a) (ch5Apply S u) =
      ch5Expectation (fun i => q i a) u :=
  ch5_matrix_expectation_preserved _ S hS.1 (hS.2.1 a) u

theorem ch13_scatter_sector {I : Type} [Fintype I] (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ) (hS : Ch13Scattering S q C) (u : TemporalAmplitude I)
    (a : Fin 3) (r : ℝ) :
    ch5Expectation (ch5SectorIndicator (fun i => q i a) r) (ch5Apply S u) =
      ch5Expectation (ch5SectorIndicator (fun i => q i a) r) u :=
  ch5_sector_weight_preserved _ r S hS.1 (hS.2.1 a) u

/-- 全ベクトル共役量のセクター確率を直接保存する。各成分の周辺分布より強い。 -/
def ch13VectorSector {I : Type} (q : I → Vec3) (r : Vec3) (i : I) : ℝ := by
  classical
  exact if q i = r then 1 else 0

theorem ch13_vector_sector_selection {I : Type} [Fintype I] (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ) (hS : Ch13Scattering S q C) (r : Vec3) :
    Ch5Selection (ch13VectorSector q r) S := by
  intro i j h
  apply ch5_vector_selection q S hS.2.1 i j
  intro he
  apply h
  simp only [ch13VectorSector, he]

theorem ch13_vector_sector_preserved {I : Type} [Fintype I] (S : Ch2Matrix I)
    (q : I → Vec3) (C : I → ℝ) (hS : Ch13Scattering S q C) (r : Vec3)
    (u : TemporalAmplitude I) :
    ch5Expectation (ch13VectorSector q r) (ch5Apply S u) = ch5Expectation (ch13VectorSector q r) u :=
  ch5_matrix_expectation_preserved _ S hS.1 (ch13_vector_sector_selection S q C hS r) u

/-! ## 13.6　具体的な交換散乱：全共役量を保つ二体系 -/

theorem ch13_pair_scattering (E F : Vec3) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (fun _ => 0) := by
  refine ⟨ch5_reflect_matrix_inner, ch5_pair_matrix_selection E F, ?_⟩
  intro i j h
  exact (h rfl).elim

/-- 二つの自由質量殻を一つの非負の制約値にまとめる。
    単なる和では相殺が起き得るため二乗和を使う。 -/
def ch13PairConstraint (b : ModelParameters) (p E F : Vec3) (i : Fin 2) : ℝ :=
  (freeMassConstraint b p (ch5ChargeA E F i))^2 +
    (freeMassConstraint b p (ch5ChargeB E F i))^2

theorem ch13_pair_constraint_iff (b : ModelParameters) (p E F : Vec3) (i : Fin 2) :
    ch13PairConstraint b p E F i = 0 ↔ Ch5PairAllowed b p E F i := by
  unfold ch13PairConstraint Ch5PairAllowed onFreeMassShell
  constructor
  · intro h
    constructor
    · by_contra hn
      have ha := sq_pos_of_ne_zero hn
      have hb := sq_nonneg (freeMassConstraint b p (ch5ChargeB E F i))
      linarith
    · by_contra hn
      have hb := sq_pos_of_ne_zero hn
      have ha := sq_nonneg (freeMassConstraint b p (ch5ChargeA E F i))
      linarith
  · rintro ⟨hA, hB⟩
    rw [hA, hB]
    norm_num

theorem ch13_pair_shell_scattering (b : ModelParameters) (p E F : Vec3) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b p E F) := by
  refine ⟨ch5_reflect_matrix_inner, ch5_pair_matrix_selection E F, ?_⟩
  intro i j h
  exfalso
  apply h
  fin_cases i <;> fin_cases j <;>
    norm_num [ch13PairConstraint, ch5ChargeA, ch5ChargeB] <;> ring

theorem ch13_pair_transition :
    ch13Transition ch5ReflectMatrix 0 0 = 9/25 ∧
      ch13Transition ch5ReflectMatrix 1 0 = 16/25 := by
  constructor <;> norm_num [ch13Transition, ch5ReflectMatrix, Complex.norm_real]

theorem ch13_pair_reversible (u : TemporalAmplitude (Fin 2)) :
    ch5Apply ch5ReflectMatrix (ch5Apply ch5ReflectMatrix u) = u := by
  rw [ch5_reflect_matrix_apply, ch5_reflect_matrix_apply, ch5_reflect_involution]

theorem ch13_pair_charge_transfer (E F : Vec3) (a : Fin 3) :
    ch5Expectation (fun i => ch5ChargeA E F i a) ch5Output -
      ch5Expectation (fun i => ch5ChargeA E F i a) ch5Input = (16/25)*(F a-E a) ∧
    ch5Expectation (fun i => ch5ChargeB E F i a) ch5Output -
      ch5Expectation (fun i => ch5ChargeB E F i a) ch5Input = -(16/25)*(F a-E a) :=
  ch5_pair_transfer E F a

/-- 質量殻に許容される入出力と、非零の内部共役量交換を同時に構成する。 -/
theorem ch13_shell_exchange_example (b : ModelParameters) (hm : 0 < b.massParameter) :
    ∃ E F : Vec3, onFreeMassShell b 0 E ∧ onFreeMassShell b 0 F ∧
      Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b 0 E F) ∧
      Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b 0 E F i) (fun _ => ch5Input) ∧
      Ch2AmplitudePhysical (fun (_ : Unit) i => Ch5PairAllowed b 0 E F i) (fun _ => ch5Output) ∧
      ch5Expectation (fun i => ch5ChargeA E F i 1) ch5Output ≠
        ch5Expectation (fun i => ch5ChargeA E F i 1) ch5Input := by
  obtain ⟨E, F, hE, hF, _, _, hne⟩ := ch5_common_positive_shell_exists b hm
  have hp := ch5_pair_input_output_physical b 0 E F hE hF
  exact ⟨E, F, hE, hF, ch13_pair_shell_scattering b 0 E F, hp.1, hp.2,
    ch5_pair_transfer_nonzero E F 1 hne⟩

/-! ## 13.7　物理的橋渡しの未決仕様
以下の Prop は定義しただけで成立しない。有限チャネルの散乱行列を、
実空間の漸近的散乱作用素と同一視しない。 -/

def Ch13PhysicalScatteringGoal {S I : Type} [Fintype I]
    (physical : S → Prop) (input output : S → TemporalAmplitude I)
    (target : TemporalAmplitude I → Prop) (actual : S → S)
    (M : Ch2Matrix I) (q : I → Vec3) (C : I → ℝ) : Prop :=
  Ch13Scattering M q C ∧ (∃ s, physical s) ∧
  (∀ u, target u → ∃ s, physical s ∧ input s = u) ∧
  (∃ u v, target u ∧ target v ∧ ch2Outer u ≠ ch2Outer v) ∧
  ∀ s, physical s → IsNormalized (input s) ∧ ch5DiagonalAction C (input s) = 0 ∧
    target (input s) ∧ physical (actual s) ∧ output (actual s) = ch5Apply M (input s)

/-- 共通ノルム空間における漸近波動作用素の候補仕様。物理実装は別条件。
    plus/minus の極限が同一の H 上で存在することを要求する。 -/
def Ch13AsymptoticGoal (H : Type) [NormedAddCommGroup H]
    (free full : ℝ → H → H) (incoming outgoing : H → H) (domain : H → Prop) : Prop :=
  (∃ x, domain x ∧ x ≠ 0) ∧ ∀ x, domain x →
    Tendsto (fun t : ℝ => full (-t) (free t x)) atBot (𝓝 (incoming x)) ∧
    Tendsto (fun t : ℝ => full (-t) (free t x)) atTop (𝓝 (outgoing x))

/-- 連続比較模型での束縛の検査仕様。外側確率の一様局在も要求する。
    tail は独立に較正された外側確率、energy は独立に同定されたエネルギー。
    閾値が連続スペクトルの下端であるという同定はここでは行わない。 -/
def Ch13BoundLocalizationGoal {S : Type} (physical : S → Prop)
    (advance : ℝ → S → S) (energy : S → ℝ) (threshold : ℝ)
    (tail : S → ℝ → ℝ) : Prop :=
  ∃ s, physical s ∧ energy s < threshold ∧
    (∀ τ, physical (advance τ s) ∧ energy (advance τ s) = energy s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ τ, tail (advance τ s) R ≤ ε

/-! ## 13.8　限定的統合と公理依存監査 -/

theorem ch13_bound_certificate (b : ModelParameters) :
    (∀ u : TemporalAmplitude (Fin 2), 0 ≤ (ch2Quadratic ch13FreeTwo u).re) ∧
    IsNormalized ch13Bound ∧ Ch13Eigen ch13WellTwo (-4) ch13Bound ∧
    (1/2 : ℝ) < bornWeight ch13Bound 0 ∧
    (∀ τ, ch2Outer (ch13Stationary b (-4) τ ch13Bound) = ch2Outer ch13Bound) :=
  ⟨ch13_free_nonneg, ch13_bound_normalized, ch13_bound_eigen, ch13_bound_localized,
    ch13_bound_stationary b⟩

theorem ch13_scatter_certificate (E F : Vec3) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (fun _ => 0) ∧
    ch13Transition ch5ReflectMatrix 0 0 = 9/25 ∧
    ch13Transition ch5ReflectMatrix 1 0 = 16/25 ∧
    (∀ u : TemporalAmplitude (Fin 2), ch5Apply ch5ReflectMatrix
      (ch5Apply ch5ReflectMatrix u) = u) :=
  ⟨ch13_pair_scattering E F, ch13_pair_transition.1, ch13_pair_transition.2, ch13_pair_reversible⟩

#print axioms ch13_periodic_quantization
#print axioms ch13_periodic_grid_energy
#print axioms ch13_dirichlet_quantization
#print axioms ch13_dirichlet_boundary
#print axioms ch13_dirichlet_energy_formula
#print axioms ch13_dirichlet_energy_pos
#print axioms ch13_sine_difference
#print axioms ch13_sine_symbol
#print axioms ch13_dirichlet_difference_eigen
#print axioms ch13_dirichlet_symbol_limit
#print axioms ch13_dirichlet_nonzero
#print axioms ch13_sine_second_deriv
#print axioms ch13_dirichlet_continuous_eigen
#print axioms ch13_stationary_density
#print axioms ch13_stationary_eigen
#print axioms ch13_stationary_schrodinger
#print axioms ch13_stationary_relational
#print axioms ch13_free_even
#print axioms ch13_free_odd
#print axioms ch13_free_nonneg
#print axioms ch13_bound_normalized
#print axioms ch13_bound_eigen
#print axioms ch13_bound_probabilities
#print axioms ch13_bound_stationary
#print axioms ch13_transition_sum
#print axioms ch13_transition_forbidden
#print axioms ch13_scatter_constraint
#print axioms ch13_scatter_normalized
#print axioms ch13_scatter_charge
#print axioms ch13_scatter_sector
#print axioms ch13_vector_sector_preserved
#print axioms ch13_pair_constraint_iff
#print axioms ch13_pair_shell_scattering
#print axioms ch13_pair_transition
#print axioms ch13_pair_reversible
#print axioms ch13_shell_exchange_example
#print axioms ch13_bound_certificate
#print axioms ch13_scatter_certificate

end TemporalReconstruction
