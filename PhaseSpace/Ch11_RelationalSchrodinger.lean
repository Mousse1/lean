module

public import PhaseSpace.Ch10_ContinuumQuantumRepresentation

/-!
# 第四部　量子力学の力学的再構成
# 第十一章　質量殻と関係的時間からの Schrödinger 方程式の導出
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第一〜第十章を継承する。古典時間を時間側の特定の一成分に固定しない。

### 入力と証明範囲
K1. 第六章の固定全保存量・補完スペクトル・時計条件付き読出しを継承する。
    時計の実在性や熱力学的時間の方向性は仮定・証明しない。
K2. 自由質量殻から候補生成子のスペクトルを得るには、読み出すエネルギーの
    同定が別に必要。単位方向への射影は比較例であり一般時計の必須条件ではない。
    固定内部ノルムと正の実効静止エネルギー M を持つ枝を比較する。
K3. 非相対論的エネルギーは正枝の静止エネルギーを引いた量の近似。
    厳密な誤差と符号を示す。質量パラメータ μ はエネルギー単位、
    実効質量 m_eff=M/c² とは区別する。
K4. 第十章の関数表現を比較用に使う。空間波動関数を物理状態と同定しない。
    有限格子と比較用平面波について自由方程式を検査する。
    実際の作用素表現・ポテンシャル・測定・連続極限は別条件。

保存則だけから相互作用・時計・位置表現・ポテンシャルの一意性は従わない。
有限 Hermitian 行列の固有スペクトルが与えられた場合の条件付き発展も扱う。
自由質量殻から一般の V(x) を導出したとは主張しない。
実行：lake build +PhaseSpace.Ch11_RelationalSchrodinger
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TemporalReconstruction

/-! ## 11.1　正のエネルギー枝と内部共役量 -/

def ch11SpatialTerm (b : ModelParameters) (p : Vec3) : ℝ :=
  b.lightSpeed^2 * normSquared p

theorem ch11_spatialTerm_nonneg (b : ModelParameters) (p : Vec3) :
    0 ≤ ch11SpatialTerm b p :=
  mul_nonneg (sq_nonneg _) (normSquared_nonneg p)

/-- 射影模型における Pythagoras の恒等式。時計の同定ではない。 -/
theorem ch11_energy_decomposition (n E : Vec3) (hn : Ch6UnitDirection n) :
    normSquared E = (energyProjection n E)^2 + normSquared (ch6TransversePart n E) := by
  have hd := ch6_transverse_decomposition n E
  calc
    normSquared E = dot3 E ((dot3 n E) • n + ch6TransversePart n E) :=
      congrArg (dot3 E) hd
    _ = _ := by
      rw [dot3_add_right, dot3_smul_right, dot3_comm E n,
        ch7_transverse_energy_dot n E hn]
      unfold energyProjection
      ring

/-- μ²-|E_perp|² は正とは限らない。正の静止ギャップは追加条件。 -/
def ch11RestSquare (b : ModelParameters) (n E : Vec3) : ℝ :=
  b.massParameter^2 - normSquared (ch6TransversePart n E)

def ch11PositiveEnergy (M q : ℝ) : ℝ := Real.sqrt (M^2+q)

theorem ch11_shell_projection_square (b : ModelParameters) (n p E : Vec3)
    (hn : Ch6UnitDirection n) (hs : onFreeMassShell b p E) :
    (energyProjection n E)^2 = ch11RestSquare b n E + ch11SpatialTerm b p := by
  have hd := ch11_energy_decomposition n E hn
  have he := (freeMassShell_iff b p E).mp hs
  unfold ch11RestSquare ch11SpatialTerm
  linarith

/-- 正の射影を観測生成子と同定する場合の候補分散関係。 -/
theorem ch11_shell_positive_projection (b : ModelParameters) (n p E : Vec3)
    (hn : Ch6UnitDirection n) (hs : onFreeMassShell b p E) (M : ℝ)
    (hM : M^2 = ch11RestSquare b n E) (he : 0 < energyProjection n E) :
    energyProjection n E = ch11PositiveEnergy M (ch11SpatialTerm b p) := by
  have h := ch11_shell_projection_square b n p E hn hs
  rw [← hM] at h
  unfold ch11PositiveEnergy
  rw [← h, Real.sqrt_sq_eq_abs, abs_of_pos he]

/-- ノルムを観測エネルギーに選んだ比較枝。射影枝と混同しない。 -/
theorem ch11_shell_magnitude_branch (b : ModelParameters) (p E : Vec3)
    (hs : onFreeMassShell b p E) :
    energyMagnitude E = ch11PositiveEnergy b.massParameter (ch11SpatialTerm b p) := by
  rw [shell_energy_magnitude b p E hs]
  unfold ch11PositiveEnergy ch11SpatialTerm
  rw [add_comm]

theorem ch11_restSquare_nonpos (b : ModelParameters) (n E : Vec3)
    (h : b.massParameter^2 ≤ normSquared (ch6TransversePart n E)) :
    ch11RestSquare b n E ≤ 0 := by
  unfold ch11RestSquare
  linarith

/-! ## 11.2　非相対論的近似の厳密な誤差
q=c²|p|²≥0, M>0。δ=√(M²+q)-M, K=q/(2M)。
Taylor 展開に依存せず、δ²+2Mδ=q を用いる。 -/

def ch11ExactKinetic (M q : ℝ) : ℝ := ch11PositiveEnergy M q - M

def ch11ApproxKinetic (M q : ℝ) : ℝ := q/(2*M)

theorem ch11_positive_energy_sq (M q : ℝ) (hq : 0 ≤ q) :
    ch11PositiveEnergy M q ^ 2 = M^2+q :=
  Real.sq_sqrt (add_nonneg (sq_nonneg M) hq)

theorem ch11_positive_energy_ge (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q) :
    M ≤ ch11PositiveEnergy M q := by
  unfold ch11PositiveEnergy
  calc
    M = Real.sqrt (M^2) := (Real.sqrt_sq hM.le).symm
    _ ≤ Real.sqrt (M^2+q) := Real.sqrt_le_sqrt (by linarith)

theorem ch11_exact_kinetic_nonneg (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q) :
    0 ≤ ch11ExactKinetic M q :=
  sub_nonneg.mpr (ch11_positive_energy_ge M q hM hq)

theorem ch11_kinetic_identity (M q : ℝ) (hq : 0 ≤ q) :
    ch11ExactKinetic M q ^ 2 + 2*M*ch11ExactKinetic M q = q := by
  unfold ch11ExactKinetic
  nlinarith [ch11_positive_energy_sq M q hq]

theorem ch11_kinetic_rationalized (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q) :
    ch11ExactKinetic M q = q/(ch11PositiveEnergy M q+M) := by
  have hn : 0 ≤ ch11PositiveEnergy M q := Real.sqrt_nonneg _
  have hd : 0 < ch11PositiveEnergy M q+M := add_pos_of_nonneg_of_pos hn hM
  apply (eq_div_iff (ne_of_gt hd)).mpr
  unfold ch11ExactKinetic
  nlinarith [ch11_positive_energy_sq M q hq]

/-- 厳密な誤差恒等式 K-δ=δ²/(2M)。 -/
theorem ch11_kinetic_error_exact (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q) :
    ch11ApproxKinetic M q - ch11ExactKinetic M q =
      ch11ExactKinetic M q ^ 2/(2*M) := by
  have hh : 2*M ≠ 0 := by positivity
  have hi := ch11_kinetic_identity M q hq
  unfold ch11ApproxKinetic
  field_simp [hh] <;> nlinarith [hi]

theorem ch11_kinetic_le_approx (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q) :
    ch11ExactKinetic M q ≤ ch11ApproxKinetic M q := by
  have he := ch11_kinetic_error_exact M q hM hq
  have hp : 0 ≤ ch11ExactKinetic M q ^ 2/(2*M) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- 一次近似の誤差上限 q²/(8M³)。q/M² が小さい領域で相対誤差も小さい。 -/
theorem ch11_kinetic_error_bound (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q) :
    0 ≤ ch11ApproxKinetic M q - ch11ExactKinetic M q ∧
    ch11ApproxKinetic M q - ch11ExactKinetic M q ≤ q^2/(8*M^3) := by
  have hδ := ch11_exact_kinetic_nonneg M q hM hq
  have hle := ch11_kinetic_le_approx M q hM hq
  have hK : 0 ≤ ch11ApproxKinetic M q := le_trans hδ hle
  have hs : ch11ExactKinetic M q ^ 2 ≤ ch11ApproxKinetic M q ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hK hδ)
    nlinarith
  have hden : 0 ≤ 2*M := by positivity
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  calc
    _ = ch11ExactKinetic M q ^ 2/(2*M) := ch11_kinetic_error_exact M q hM hq
    _ ≤ ch11ApproxKinetic M q ^ 2/(2*M) := div_le_div_of_nonneg_right hs hden
    _ = q^2/(8*M^3) := by
      unfold ch11ApproxKinetic
      field_simp [ne_of_gt hM] <;> ring

/-- c² の換算を明記する。M は質量ではなく静止エネルギー。 -/
def ch11EffectiveMass (b : ModelParameters) (M : ℝ) : ℝ := M/b.lightSpeed^2

theorem ch11_effective_mass_pos (b : ModelParameters) (M : ℝ) (hM : 0 < M) :
    0 < ch11EffectiveMass b M := by
  unfold ch11EffectiveMass
  exact div_pos hM (sq_pos_of_ne_zero (ne_of_gt b.lightSpeed_pos))

def ch11FreeKinetic (b : ModelParameters) (M : ℝ) (p : Vec3) : ℝ :=
  ch11ApproxKinetic M (ch11SpatialTerm b p)

theorem ch11_free_kinetic_mass (b : ModelParameters) (M : ℝ) (p : Vec3) (hM : 0 < M) :
    ch11FreeKinetic b M p = normSquared p/(2*ch11EffectiveMass b M) := by
  unfold ch11FreeKinetic ch11ApproxKinetic ch11SpatialTerm ch11EffectiveMass
  field_simp [ne_of_gt hM, ne_of_gt b.lightSpeed_pos] <;> ring

theorem ch11_free_error (b : ModelParameters) (M : ℝ) (p : Vec3) (hM : 0 < M) :
    0 ≤ ch11FreeKinetic b M p - ch11ExactKinetic M (ch11SpatialTerm b p) ∧
    ch11FreeKinetic b M p - ch11ExactKinetic M (ch11SpatialTerm b p) ≤
      (ch11SpatialTerm b p)^2/(8*M^3) :=
  ch11_kinetic_error_bound M _ hM (ch11_spatialTerm_nonneg b p)

/-! ## 11.3　関係的時計と自由生成子
p_i は比較スペクトル。異なる古典空間運動量のモードを第2章の同一ブロックに
無条件に重ね合わせない。時計の e_i と分散関係の同定を明示する。 -/

def ch11ExactSpectrum {I : Type} (b : ModelParameters) (M : ℝ) (p : I → Vec3) : I → ℝ :=
  fun i => ch11PositiveEnergy M (ch11SpatialTerm b (p i))

def ch11ShiftSpectrum {I : Type} (e : I → ℝ) (r : ℝ) : I → ℝ := fun i => e i-r

def ch11NRSpectrum {I : Type} (b : ModelParameters) (M : ℝ) (p : I → Vec3) : I → ℝ :=
  fun i => ch11FreeKinetic b M (p i)

/-- 固定全エネルギーのうち、観測される生成子 e を同定する条件。 -/
def Ch11DispersionIdentification {I : Type} (b : ModelParameters) (M : ℝ)
    (p : I → Vec3) (e : I → ℝ) : Prop := e = ch11ExactSpectrum b M p

theorem ch11_rest_shift_phase {I : Type} (b : ModelParameters) (e : I → ℝ)
    (r τ : ℝ) (u : TemporalAmplitude I) :
    ch6SystemAmplitude b (ch11ShiftSpectrum e r) τ u =
      fun i => phase (τ*r/b.hbar) * ch6SystemAmplitude b e τ u i := by
  funext i
  unfold ch6SystemAmplitude ch11ShiftSpectrum
  rw [show τ*(-(e i-r)/b.hbar) = τ*r/b.hbar+τ*(-e i/b.hbar) by ring,
    phase_add]
  ring

theorem ch11_rest_shift_density {I : Type} (b : ModelParameters) (e : I → ℝ)
    (r τ : ℝ) (u : TemporalAmplitude I) :
    ch2Outer (ch6SystemAmplitude b (ch11ShiftSpectrum e r) τ u) =
      ch2Outer (ch6SystemAmplitude b e τ u) := by
  rw [ch11_rest_shift_phase]
  exact ch6_globalPhase_outer _ (phase_norm _) _

/-- 関係的読出しと静止エネルギー除去は同じ密度行列を与える。 -/
theorem ch11_relational_kinetic_density {I : Type} [Fintype I] (b : ModelParameters)
    (e k : I → ℝ) (Q M τ : ℝ) (hc : Ch6Complementary e k Q)
    (u : TemporalAmplitude I) :
    ch2Outer (ch6Conditional b k τ u) =
      ch2Outer (ch6SystemAmplitude b (ch11ShiftSpectrum e M) τ u) := by
  rw [ch6_conditional_density b e k Q τ hc, ch11_rest_shift_density]

/-- 厳密生成子の静止エネルギー除去。古典時間を基礎変数として追加しない。 -/
theorem ch11_exact_schrodinger {I : Type} (b : ModelParameters) (M : ℝ) (p : I → Vec3)
    (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ =>
      ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) t u i) τ =
      (ch11ExactKinetic M (ch11SpatialTerm b (p i)) : ℂ)*
        ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) τ u i :=
  ch6_system_schrodinger b _ u i τ

/-- NR 生成子での比較発展。厳密相対論的発展そのものではない。 -/
theorem ch11_nr_schrodinger {I : Type} (b : ModelParameters) (M : ℝ) (p : I → Vec3)
    (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ =>
      ch6SystemAmplitude b (ch11NRSpectrum b M p) t u i) τ =
      (ch11FreeKinetic b M (p i) : ℂ)*ch6SystemAmplitude b (ch11NRSpectrum b M p) τ u i :=
  ch6_system_schrodinger b _ u i τ

theorem ch11_evolution_normalized {I : Type} [Fintype I] (b : ModelParameters)
    (e : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u) :
    IsNormalized (ch6SystemAmplitude b e τ u) := by
  change totalWeight (ch6SystemAmplitude b e τ u) = 1
  rw [ch6_system_weight]
  exact hu

theorem ch11_evolution_support {I : Type} (b : ModelParameters) (e : I → ℝ)
    (allowed : I → Prop) (τ : ℝ) (u : TemporalAmplitude I) (hu : Ch9Support allowed u) :
    Ch9Support allowed (ch6SystemAmplitude b e τ u) := by
  intro i hi
  simp [ch6SystemAmplitude, hu i hi]

theorem ch11_diagonal_expectation_preserved {I : Type} [Fintype I] (b : ModelParameters)
    (e q : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    ch5Expectation q (ch6SystemAmplitude b e τ u) = ch5Expectation q u := by
  rw [ch5_expectation_formula, ch5_expectation_formula]
  simp_rw [ch6_system_mode_weight]

/-- 有限モードの期待エネルギー誤差。各モードの誤差上限を重み付きで合計する。 -/
theorem ch11_expectation_error {I : Type} [Fintype I] (b : ModelParameters)
    (M : ℝ) (hM : 0 < M) (p : I → Vec3) (u : TemporalAmplitude I) :
    let exactE := ch11ShiftSpectrum (ch11ExactSpectrum b M p) M
    let approxE := ch11NRSpectrum b M p
    0 ≤ ch5Expectation approxE u - ch5Expectation exactE u ∧
      ch5Expectation approxE u - ch5Expectation exactE u ≤
        ∑ i, ((ch11SpatialTerm b (p i))^2/(8*M^3))*bornWeight u i := by
  dsimp only
  simp only [ch5_expectation_formula, ← Finset.sum_sub_distrib]
  have he (i : I) :
      ch11NRSpectrum b M p i * bornWeight u i -
        ch11ShiftSpectrum (ch11ExactSpectrum b M p) M i * bornWeight u i =
      (ch11FreeKinetic b M (p i)-ch11ExactKinetic M (ch11SpatialTerm b (p i)))*
        bornWeight u i := by
    unfold ch11NRSpectrum ch11ShiftSpectrum ch11ExactSpectrum ch11ExactKinetic
    ring
  simp_rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (ch11_free_error b M (p i) hM).1 (bornWeight_nonneg u i)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (ch11_free_error b M (p i) hM).2 (bornWeight_nonneg u i)

/-! ## 11.4　有限非対角 Hamiltonian への条件付き移行
W の列をエネルギー固有ベクトルとする。固有基底や物理実装を自動的に仮定しない。
有限行列 H の対角化条件を満たせば、時計側の位相から H の方程式が得られる。
-/

def Ch11Intertwines {I : Type} [Fintype I] (W H : Ch2Matrix I) (e : I → ℝ) : Prop :=
  ∀ u, ch5Apply W (ch5DiagonalAction e u) = ch5Apply H (ch5Apply W u)

/-- 成分ごとの有限和微分。Mathlib の有限和補題を使用する。 -/
theorem ch11_finite_sum_deriv {I : Type} (s : Finset I)
    (f : I → ℝ → ℂ) (g : I → ℂ) (τ : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (g i) τ) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, g i) τ := by
  exact HasDerivAt.fun_sum h

/-- 基底変換後の条件付き振幅。 -/
def ch11Synthesized {I : Type} [Fintype I] (b : ModelParameters) (W : Ch2Matrix I)
    (e : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  ch5Apply W (ch6SystemAmplitude b e τ u)

theorem ch11_synthesized_deriv {I : Type} [Fintype I] (b : ModelParameters)
    (W : Ch2Matrix I) (e : I → ℝ) (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => ch11Synthesized b W e t u i)
      (∑ j, W i j * deriv (fun t : ℝ => ch6SystemAmplitude b e t u j) τ) τ := by
  unfold ch11Synthesized ch5Apply
  apply ch11_finite_sum_deriv
  intro j _
  have hd := ch6_system_deriv b e u j τ
  rw [hd.deriv]
  convert hd.const_mul (W i j) using 1 <;>
    first | rfl | (funext t; rfl) | ring

/-- H の固有表示が与えられたとき、有限行列の Schrödinger 方程式を得る。 -/
theorem ch11_intertwined_schrodinger {I : Type} [Fintype I] (b : ModelParameters)
    (W H : Ch2Matrix I) (e : I → ℝ) (hW : Ch11Intertwines W H e)
    (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ => ch11Synthesized b W e t u i) τ =
      ch5Apply H (ch11Synthesized b W e τ u) i := by
  rw [(ch11_synthesized_deriv b W e u i τ).deriv, Finset.mul_sum]
  calc
    _ = ∑ j, W i j * ch5DiagonalAction e (ch6SystemAmplitude b e τ u) j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← ch6_system_schrodinger b e u j τ]
      ring
    _ = _ := congrFun (hW (ch6SystemAmplitude b e τ u)) i

theorem ch11_synthesized_weight {I : Type} [Fintype I] (b : ModelParameters)
    (W : Ch2Matrix I) (hW : Ch5InnerPreserving (ch5Apply W))
    (e : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) :
    totalWeight (ch11Synthesized b W e τ u) = totalWeight u := by
  unfold ch11Synthesized
  rw [ch5_innerPreserving_weight _ hW, ch6_system_weight]

/-! ## 11.5　有限差分の自由方程式と固定モード極限 -/

def ch11GridSpectrum (b : ModelParameters) (m a : ℝ) (n : ℕ) (j : Fin (n+1)) : ℝ :=
  b.hbar^2/(2*m) * (ch4LaplacianSymbol a (ch4Root n^j.val)).re

def ch11GridWave (b : ModelParameters) (m a : ℝ) (n : ℕ) (j : Fin (n+1))
    (τ : ℝ) : TemporalAmplitude (Fin (n+1)) :=
  ch6SystemAmplitude b (fun _ => ch11GridSpectrum b m a n j) τ (ch4FourierMode n j)

theorem ch11_grid_energy_nonneg (b : ModelParameters) (m a : ℝ) (hm : 0 < m)
    (n : ℕ) (j : Fin (n+1)) : 0 ≤ ch11GridSpectrum b m a n j := by
  unfold ch11GridSpectrum
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (ch4_fourier_symbol_nonneg n a j)

theorem ch11_grid_wave_eigen (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (j l : Fin (n+1)) (τ : ℝ) :
    ((b.hbar^2/(2*m) : ℝ) : ℂ)*ch4Laplacian a (ch11GridWave b m a n j τ) l =
      (ch11GridSpectrum b m a n j : ℂ)*ch11GridWave b m a n j τ l := by
  let g := phase (τ*(-ch11GridSpectrum b m a n j/b.hbar))
  have hw (r : Fin (n+1)) : ch11GridWave b m a n j τ r = ch4FourierMode n j r*g := rfl
  have hl : ch4Laplacian a (ch11GridWave b m a n j τ) l =
      ch4Laplacian a (ch4FourierMode n j) l*g := by
    unfold ch4Laplacian ch4Shift ch4BackShift
    simp only [hw]
    ring
  have hreal : ch4LaplacianSymbol a (ch4Root n^j.val) =
      (((ch4LaplacianSymbol a (ch4Root n^j.val)).re : ℝ) : ℂ) := by
    rw [ch4_laplacian_symbol_real a _ (ch4_fourier_root_norm n j), Complex.ofReal_re]
  rw [hl, ch4_fourier_eigen, hw, hreal]
  unfold ch11GridSpectrum
  push_cast <;> ring

theorem ch11_grid_schrodinger (b : ModelParameters) (m a : ℝ) (n : ℕ)
    (j l : Fin (n+1)) (τ : ℝ) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ => ch11GridWave b m a n j t l) τ =
      ((b.hbar^2/(2*m) : ℝ) : ℂ)*ch4Laplacian a (ch11GridWave b m a n j τ) l := by
  rw [ch11_grid_wave_eigen]
  exact ch6_system_schrodinger b _ _ l τ

/-- 固定周期長の各固定モードでのエネルギー収束。作用素全体の収束ではない。 -/
theorem ch11_grid_energy_limit (b : ModelParameters) (mass L : ℝ) (hL : 0 < L)
    (j : ℕ) :
    Tendsto (fun n : ℕ => ch11GridSpectrum b mass (ch10Spacing L n) n (ch10FixedMode j n))
      atTop (𝓝 (b.hbar^2/(2*mass)*(2*Real.pi*(j : ℝ)/L)^2)) := by
  have h := (ch10_fixed_mode_limit L hL j).const_mul (b.hbar^2/(2*mass))
  change Tendsto (fun n : ℕ => b.hbar^2/(2*mass) *
    (ch4LaplacianSymbol (ch10Spacing L n) (ch4Root n ^ (ch10FixedMode j n).val)).re)
    atTop (𝓝 (b.hbar^2/(2*mass)*(2*Real.pi*(j : ℝ)/L)^2))
  exact h

/-! ## 11.6　比較用平面波上の三次元自由 Schrödinger 方程式
L² 状態としての平面波ではない。ここでの x は第十章の比較用関数の引数。
空間量子性の物理的再構成は第7〜10章の橋渡し条件に依存する。 -/

def ch11Plane (b : ModelParameters) (p : Vec3) (e τ : ℝ) : Ch10ComparisonWave :=
  fun x => phase (dot3 p x/b.hbar) * phase (τ*(-e/b.hbar))

def ch11Partial (f : Ch10ComparisonWave) (a : Fin 3) : Ch10ComparisonWave :=
  fun x => deriv (fun s : ℝ => f (x+s • axis a)) 0

def ch11Laplacian (f : Ch10ComparisonWave) : Ch10ComparisonWave := fun x =>
  ch11Partial (ch11Partial f 0) 0 x + ch11Partial (ch11Partial f 1) 1 x +
    ch11Partial (ch11Partial f 2) 2 x

theorem ch11_plane_line (b : ModelParameters) (p : Vec3) (e τ : ℝ)
    (x : Vec3) (a : Fin 3) (s : ℝ) :
    ch11Plane b p e τ (x+s • axis a) =
      ch11Plane b p e τ x * phase (s*(p a/b.hbar)) := by
  unfold ch11Plane
  rw [dot3_add_right, dot3_smul_right, ch4_dot_axis, add_div,
    show s*p a/b.hbar = s*(p a/b.hbar) by ring, phase_add]
  ring

/-- 一方向の指数位相微分を第4章から再利用。 -/
theorem ch11_line_deriv_zero (A : ℂ) (k : ℝ) :
    deriv (fun s : ℝ => A*phase (s*k)) 0 = Complex.I*(k : ℂ)*A := by
  have hd := (ch4_character_deriv A k 0).deriv
  simpa [phase] using hd

theorem ch11_plane_partial (b : ModelParameters) (p : Vec3) (e τ : ℝ)
    (x : Vec3) (a : Fin 3) :
    ch11Partial (ch11Plane b p e τ) a x =
      Complex.I*((p a/b.hbar : ℝ) : ℂ)*ch11Plane b p e τ x := by
  unfold ch11Partial
  have hf : (fun s : ℝ => ch11Plane b p e τ (x+s • axis a)) =
      fun s => ch11Plane b p e τ x*phase (s*(p a/b.hbar)) := by
    funext s
    exact ch11_plane_line b p e τ x a s
  rw [hf]
  exact ch11_line_deriv_zero _ _

theorem ch11_plane_second_partial (b : ModelParameters) (p : Vec3) (e τ : ℝ)
    (x : Vec3) (a : Fin 3) :
    ch11Partial (ch11Partial (ch11Plane b p e τ) a) a x =
      -(((p a/b.hbar)^2 : ℝ) : ℂ)*ch11Plane b p e τ x := by
  unfold ch11Partial
  have hf : (fun s : ℝ => deriv (fun t : ℝ =>
      ch11Plane b p e τ ((x+s • axis a)+t • axis a)) 0) =
      fun s => (Complex.I*((p a/b.hbar : ℝ) : ℂ)*ch11Plane b p e τ x)*
        phase (s*(p a/b.hbar)) := by
    funext s
    change ch11Partial (ch11Plane b p e τ) a (x+s • axis a) = _
    rw [ch11_plane_partial, ch11_plane_line]
    ring
  rw [hf, ch11_line_deriv_zero]
  rw [Complex.ofReal_pow]
  calc
    _ = Complex.I^2 * ((p a/b.hbar : ℝ) : ℂ)^2 *
        ch11Plane b p e τ x := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem ch11_plane_laplacian (b : ModelParameters) (p : Vec3) (e τ : ℝ) (x : Vec3) :
    ch11Laplacian (ch11Plane b p e τ) x =
      -((normSquared p/b.hbar^2 : ℝ) : ℂ)*ch11Plane b p e τ x := by
  unfold ch11Laplacian
  rw [ch11_plane_second_partial, ch11_plane_second_partial, ch11_plane_second_partial]
  have hs : (p 0/b.hbar)^2+(p 1/b.hbar)^2+(p 2/b.hbar)^2 = normSquared p/b.hbar^2 := by
    unfold normSquared dot3
    field_simp [ne_of_gt b.hbar_pos] <;> ring
  rw [← hs]
  push_cast <;> ring

theorem ch11_plane_time (b : ModelParameters) (p : Vec3) (e τ : ℝ) (x : Vec3) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ => ch11Plane b p e t x) τ =
      (e : ℂ)*ch11Plane b p e τ x :=
  ch6_system_schrodinger b (fun _ : Unit => e)
    (fun _ : Unit => phase (dot3 p x/b.hbar)) () τ

def ch11FreeHamiltonian (b : ModelParameters) (m : ℝ) (f : Ch10ComparisonWave) :
    Ch10ComparisonWave := fun x => -((b.hbar^2/(2*m) : ℝ) : ℂ)*ch11Laplacian f x

theorem ch11_plane_free_eigen (b : ModelParameters) (m : ℝ) (hm : 0 < m)
    (p : Vec3) (e τ : ℝ) (x : Vec3) :
    ch11FreeHamiltonian b m (ch11Plane b p e τ) x =
      ((normSquared p/(2*m) : ℝ) : ℂ)*ch11Plane b p e τ x := by
  unfold ch11FreeHamiltonian
  rw [ch11_plane_laplacian]
  have h : (b.hbar^2/(2*m))*(normSquared p/b.hbar^2) = normSquared p/(2*m) := by
    field_simp [ne_of_gt hm, ne_of_gt b.hbar_pos] <;> ring
  calc
    _ = (((b.hbar^2/(2*m))*(normSquared p/b.hbar^2) : ℝ) : ℂ)*
        ch11Plane b p e τ x := by push_cast; ring
    _ = _ := by rw [h]

/-- 自由 NR 方程式。エネルギーは 11.2 の近似生成子から取る。 -/
theorem ch11_plane_free_schrodinger (b : ModelParameters) (M : ℝ) (hM : 0 < M)
    (p : Vec3) (τ : ℝ) (x : Vec3) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ => ch11Plane b p (ch11FreeKinetic b M p) t x) τ =
      ch11FreeHamiltonian b (ch11EffectiveMass b M)
        (ch11Plane b p (ch11FreeKinetic b M p) τ) x := by
  rw [ch11_plane_time, ch11_plane_free_eigen b _ (ch11_effective_mass_pos b M hM),
    ch11_free_kinetic_mass b M p hM]

/-! ## 11.7　ポテンシャルと物理的同定の条件
V はエネルギー単位、W は質量殻の二乗エネルギーに加える量。別物である。
一定 V の比較例と、一般 V の実装に必要な仕様を区別する。 -/

def ch11Hamiltonian (b : ModelParameters) (m : ℝ) (V : Vec3 → ℝ)
    (f : Ch10ComparisonWave) : Ch10ComparisonWave :=
  fun x => ch11FreeHamiltonian b m f x + (V x : ℂ)*f x

/-- 一定ポテンシャルは比較用自由平面波にエネルギーの定数を加える。 -/
theorem ch11_constant_potential_plane (b : ModelParameters) (M : ℝ) (hM : 0 < M)
    (p : Vec3) (V τ : ℝ) (x : Vec3) :
    Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ =>
      ch11Plane b p (ch11FreeKinetic b M p+V) t x) τ =
      ch11Hamiltonian b (ch11EffectiveMass b M) (fun _ => V)
        (ch11Plane b p (ch11FreeKinetic b M p+V) τ) x := by
  rw [ch11_plane_time]
  unfold ch11Hamiltonian
  rw [ch11_plane_free_eigen b _ (ch11_effective_mass_pos b M hM),
    ← ch11_free_kinetic_mass b M p hM]
  push_cast <;> ring

/-- W=2MV+V² は静止時の二乗エネルギーを (M+V)² にする例。
    この W が実際に質量殻へ入る相互作用であるとは主張しない。 -/
theorem ch11_squared_potential_rest (M V : ℝ) (h : 0 ≤ M+V) :
    ch11PositiveEnergy M (2*M*V+V^2) = M+V := by
  unfold ch11PositiveEnergy
  rw [show M^2+(2*M*V+V^2) = (M+V)^2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg h]

/-- 残された物理的橋渡し。物理状態の関係的履歴を比較関数へ写し、
    実際の Hamiltonian 作用と比較用微分作用素が一致するかを検査する。
    goal 自体は公理ではなく、実装の存在は未証明。 -/
def Ch11PhysicalDynamicsGoal {S : Type} (b : ModelParameters) (m : ℝ)
    (V : Vec3 → ℝ) (physical : S → Prop) (repr : S → Ch10ComparisonWave)
    (target : Ch10ComparisonWave → Prop) (history : ℝ → S → S)
    (actualEnergyAction : S → Ch10ComparisonWave) : Prop :=
  0 < m ∧ (∃ s, physical s) ∧
  (∀ s, physical s → target (repr s)) ∧
  (∀ f, target f → ∃ s, physical s ∧ repr s = f) ∧
  (∃ s x, physical s ∧ repr s x ≠ 0) ∧
  (∀ τ s, physical s → physical (history τ s)) ∧
  (∀ s, physical s → actualEnergyAction s = ch11Hamiltonian b m V (repr s)) ∧
  (∀ τ s x, physical s → DifferentiableAt ℝ (fun t => repr (history t s) x) τ ∧
    Complex.I*(b.hbar : ℂ)*deriv (fun t => repr (history t s) x) τ =
      actualEnergyAction (history τ s) x)

/-! ## 11.8　限定的統合
正のギャップを持つ自由分散関係の候補と、関係的時計による条件付き方程式を接続。
同一物理模型の連続 Schrödinger 表現を再構成したとは主張しない。 -/

theorem ch11_shell_nr_certificate (b : ModelParameters) (n p E : Vec3)
    (hn : Ch6UnitDirection n) (hs : onFreeMassShell b p E) (M : ℝ) (hM : 0 < M)
    (hgap : M^2 = ch11RestSquare b n E) (he : 0 < energyProjection n E) :
    energyProjection n E = ch11PositiveEnergy M (ch11SpatialTerm b p) ∧
    0 ≤ ch11FreeKinetic b M p - (energyProjection n E-M) ∧
    ch11FreeKinetic b M p - (energyProjection n E-M) ≤ (ch11SpatialTerm b p)^2/(8*M^3) := by
  have hp := ch11_shell_positive_projection b n p E hn hs M hgap he
  refine ⟨hp, ?_⟩
  rw [hp]
  exact ch11_free_error b M p hM

/-- 任意の有限補完スペクトルで厳密発展を得る。M の固定が共通位相除去の条件。 -/
theorem ch11_relational_certificate {I : Type} [Fintype I] (b : ModelParameters)
    (M : ℝ) (p : I → Vec3) (k : I → ℝ) (Q : ℝ)
    (hc : Ch6Complementary (ch11ExactSpectrum b M p) k Q)
    (u : TemporalAmplitude I) (hu : IsNormalized u) :
    (∀ τ, ch2Outer (ch6Conditional b k τ u) = ch2Outer
      (ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) τ u)) ∧
    (∀ τ, IsNormalized (ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) τ u)) ∧
    (∀ (i : I) (τ : ℝ), Complex.I*(b.hbar : ℂ)*deriv (fun t : ℝ =>
      ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) t u i) τ =
        (ch11ExactKinetic M (ch11SpatialTerm b (p i)) : ℂ)*
          ch6SystemAmplitude b (ch11ShiftSpectrum (ch11ExactSpectrum b M p) M) τ u i) := by
  exact ⟨fun τ => ch11_relational_kinetic_density b _ k Q M τ hc u,
    fun τ => ch11_evolution_normalized b _ τ u hu, ch11_exact_schrodinger b M p u⟩

/-! ## 11.9　公理依存監査（実行結果ではない） -/

#print axioms ch11_energy_decomposition
#print axioms ch11_shell_projection_square
#print axioms ch11_shell_positive_projection
#print axioms ch11_shell_magnitude_branch
#print axioms ch11_kinetic_identity
#print axioms ch11_kinetic_rationalized
#print axioms ch11_kinetic_error_exact
#print axioms ch11_kinetic_error_bound
#print axioms ch11_free_kinetic_mass
#print axioms ch11_free_error
#print axioms ch11_rest_shift_density
#print axioms ch11_relational_kinetic_density
#print axioms ch11_exact_schrodinger
#print axioms ch11_nr_schrodinger
#print axioms ch11_evolution_normalized
#print axioms ch11_evolution_support
#print axioms ch11_diagonal_expectation_preserved
#print axioms ch11_expectation_error
#print axioms ch11_intertwined_schrodinger
#print axioms ch11_synthesized_weight
#print axioms ch11_grid_wave_eigen
#print axioms ch11_grid_schrodinger
#print axioms ch11_grid_energy_limit
#print axioms ch11_plane_partial
#print axioms ch11_plane_second_partial
#print axioms ch11_plane_laplacian
#print axioms ch11_plane_free_schrodinger
#print axioms ch11_constant_potential_plane
#print axioms ch11_squared_potential_rest
#print axioms ch11_shell_nr_certificate
#print axioms ch11_relational_certificate

end TemporalReconstruction
