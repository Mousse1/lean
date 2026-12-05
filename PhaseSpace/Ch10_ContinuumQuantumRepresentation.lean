module

public import PhaseSpace.Ch09_EmergentWeylAlgebra

/-!
# 第三部　時間的構造からの空間的量子性の導出
# 第十章　連続極限・不確定性原理・空間波動関数の再構成
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第一〜第九章を継承する。

K1. 第一章の有限時間側内積と規格化を採用する。関数型の sup ノルムでは
    なく EuclideanSpace の ℓ² ノルムに移して Cauchy–Schwarz を適用する。
K2. 実効観測量の候補には内積に関する対称性を要求する。有限次元では
    線形な対称演算子は自己共役。空間位置・運動量との同定は未証明。
K3. 第四章の最近接差分のスカラー記号を連続波数へ比較する。
    格子間隔の極限と Hilbert 空間・作用素全体の収束を区別する。
K4. 連続 Weyl 関係の比較表現を関数上に構成する。これは物理状態として
    空間波動関数を追加することではない。L² 表現の構成、正則既約表現の
    一意性 (Stone–von Neumann)、格子からの物理的埋め込みは別課題。
    微分による CCR は微分可能な関数の点ごとの恒等式に限定する。

本章で証明するもの：有限 Cauchy–Schwarz、分散の非負性、Robertson 型
不等式、交換子期待値の下限、二モードの非可換観測例、差分記号の連続極限、
連続関数上の Weyl 関係・群法則・逆作用・点ごとの連続性、微分可能な
比較関数上の CCR。標準の ℏ/2 の下限は適切な交換子条件からの条件付き結果。

全保存量・質量殻・時計読出し・物理的測定と同時に整合する連続表現の存在を
主張しない。有限次元で厳密な CCR が成立するという主張もしない。

実行：lake build +PhaseSpace.Ch10_ContinuumQuantumRepresentation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TemporalReconstruction

/-! ## 10.1　有限時間側内積と Cauchy–Schwarz -/

/-- 関数型の sup ノルムを誤って使わないための ℓ² 表現。 -/
def ch10HilbertVector {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    EuclideanSpace ℂ I := WithLp.toLp 2 u

theorem ch10_hilbert_inner {I : Type} [Fintype I]
    (u v : TemporalAmplitude I) :
    inner ℂ (ch10HilbertVector u) (ch10HilbertVector v) =
      temporalInner u v := by
  unfold ch10HilbertVector
  rw [PiLp.inner_apply]
  unfold temporalInner
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  change v i * star (u i) = star (u i) * v i
  exact mul_comm _ _

theorem ch10_hilbert_norm_sq {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    ‖ch10HilbertVector u‖^2 = totalWeight u := by
  rw [ch10HilbertVector, EuclideanSpace.norm_sq_eq]
  rfl

/-- 既存の有限時間側内積についての Cauchy–Schwarz の二乗形。 -/
theorem ch10_cauchy_schwarz {I : Type} [Fintype I] (u v : TemporalAmplitude I) :
    ‖temporalInner u v‖^2 ≤ totalWeight u * totalWeight v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (ch10HilbertVector u) (ch10HilbertVector v)
  rw [ch10_hilbert_inner] at h
  have hsq : ‖temporalInner u v‖^2 ≤
      (‖ch10HilbertVector u‖ * ‖ch10HilbertVector v‖)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, ch10_hilbert_norm_sq, ch10_hilbert_norm_sq] at hsq

/-- 複素数の虚部の二乗はノルムの二乗を超えない。 -/
theorem ch10_im_sq_le_norm_sq (z : ℂ) : z.im^2 ≤ ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.re]

theorem ch10_complex_norm_parts (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem ch10_inner_conjugate {I : Type} [Fintype I] (u v : TemporalAmplitude I) :
    star (temporalInner u v) = temporalInner v u := by
  unfold temporalInner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [star_mul, mul_comm]

theorem ch10_inner_im_swap {I : Type} [Fintype I] (u v : TemporalAmplitude I) :
    (temporalInner u v).im = -(temporalInner v u).im := by
  have h := congrArg Complex.im (ch10_inner_conjugate v u)
  simpa [Complex.star_def] using h.symm

/-! ## 10.2　有限観測量の分散と Robertson–Schrödinger 不等式 -/

/-- 内積対称性。線形性は LinearMap 型で要求する。 -/
def Ch10Symmetric {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) : Prop :=
  ∀ u v, temporalInner (A u) v = temporalInner u (A v)

def ch10Mean {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (u : TemporalAmplitude I) : ℝ :=
  (temporalInner u (A u)).re

def ch10Centered {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (u : TemporalAmplitude I) :
    TemporalAmplitude I := fun i => A u i - (ch10Mean A u : ℂ)*u i

def ch10Variance {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (u : TemporalAmplitude I) : ℝ :=
  totalWeight (ch10Centered A u)

def ch10CommExpectation {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (u : TemporalAmplitude I) : ℂ :=
  temporalInner u (A (B u)) - temporalInner u (B (A u))

theorem ch10_variance_nonneg {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (u : TemporalAmplitude I) :
    0 ≤ ch10Variance A u := totalWeight_nonneg _

theorem ch10_symmetric_expectation_real {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (hA : Ch10Symmetric A)
    (u : TemporalAmplitude I) : (temporalInner u (A u)).im = 0 := by
  have h := ch10_inner_im_swap u (A u)
  rw [hA u u] at h
  linarith

theorem ch10_inner_sub_left {I : Type} [Fintype I] (u v w : TemporalAmplitude I) :
    temporalInner (u-v) w = temporalInner u w - temporalInner v w := by
  unfold temporalInner
  simp only [Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

theorem ch10_inner_sub_right {I : Type} [Fintype I] (u v w : TemporalAmplitude I) :
    temporalInner u (v-w) = temporalInner u v - temporalInner u w := by
  unfold temporalInner
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ch10_inner_scale_left {I : Type} [Fintype I] (r : ℝ) (u v : TemporalAmplitude I) :
    temporalInner (fun i => (r : ℂ)*u i) v = (r : ℂ)*temporalInner u v := by
  unfold temporalInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hr : star (r : ℂ) = (r : ℂ) := by simp
  rw [star_mul, hr]
  ring

theorem ch10_inner_scale_right {I : Type} [Fintype I] (r : ℝ) (u v : TemporalAmplitude I) :
    temporalInner u (fun i => (r : ℂ)*v i) = (r : ℂ)*temporalInner u v := by
  unfold temporalInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- 中心化した二つの作用の虚部は元の作用の内積の虚部に等しい。 -/
theorem ch10_centered_im {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (hA : Ch10Symmetric A) (hB : Ch10Symmetric B) (u : TemporalAmplitude I) :
    (temporalInner (ch10Centered A u) (ch10Centered B u)).im =
      (temporalInner (A u) (B u)).im := by
  have ha := ch10_symmetric_expectation_real A hA u
  have hb := ch10_symmetric_expectation_real B hB u
  have ha' : (temporalInner (A u) u).im = 0 := by rw [hA u u, ha]
  have hu : (temporalInner u u).im = 0 := by rw [temporalInner_self]; simp
  change (temporalInner (A u - (fun i => (ch10Mean A u : ℂ)*u i))
    (B u - (fun i => (ch10Mean B u : ℂ)*u i))).im = _
  rw [ch10_inner_sub_left, ch10_inner_sub_right, ch10_inner_sub_right,
    ch10_inner_scale_right, ch10_inner_scale_left, ch10_inner_scale_left,
    ch10_inner_scale_right]
  simp [Complex.sub_im, Complex.mul_im, ha', hb, hu]

/-- 規格化入力では中心化作用の二乗ノルムは通常の分散に一致する。 -/
theorem ch10_variance_formula {I : Type} [Fintype I]
    (A : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (hA : Ch10Symmetric A) (u : TemporalAmplitude I) (hu : IsNormalized u) :
    ch10Variance A u = totalWeight (A u) - (ch10Mean A u)^2 := by
  change totalWeight u = 1 at hu
  have hreal : (temporalInner (A u) u).re = ch10Mean A u := by
    rw [hA u u]
    rfl
  have hreal' : (temporalInner u (A u)).re = ch10Mean A u := rfl
  have hself : temporalInner u u = 1 := by rw [temporalInner_self, hu] <;> norm_num
  have he := temporalInner_self (ch10Centered A u)
  have hre := congrArg Complex.re he
  rw [Complex.ofReal_re] at hre
  change (temporalInner (A u - (fun i => (ch10Mean A u : ℂ)*u i))
    (A u - (fun i => (ch10Mean A u : ℂ)*u i))).re = ch10Variance A u at hre
  rw [ch10_inner_sub_left, ch10_inner_sub_right, ch10_inner_sub_right,
    ch10_inner_scale_right, ch10_inner_scale_left, ch10_inner_scale_left,
    ch10_inner_scale_right, temporalInner_self (A u), hself] at hre
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, mul_zero, sub_zero, mul_one] at hre
  rw [hreal, hreal'] at hre
  nlinarith

/-- 交換子期待値の虚部は中心化内積の虚部の二倍。 -/
theorem ch10_comm_im {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (hA : Ch10Symmetric A) (hB : Ch10Symmetric B) (u : TemporalAmplitude I) :
    (ch10CommExpectation A B u).im =
      2*(temporalInner (ch10Centered A u) (ch10Centered B u)).im := by
  rw [ch10_centered_im A B hA hB u]
  unfold ch10CommExpectation
  rw [← hA u (B u), ← hB u (A u), Complex.sub_im]
  have h := ch10_inner_im_swap (A u) (B u)
  linarith

/-- 中心化内積の実部と虚部の両方を含む不等式。
    規格化された u では通常の分散と共分散の式となる。 -/
theorem ch10_schrodinger_bound {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I) (u : TemporalAmplitude I) :
    (temporalInner (ch10Centered A u) (ch10Centered B u)).re^2 +
    (temporalInner (ch10Centered A u) (ch10Centered B u)).im^2 ≤
      ch10Variance A u * ch10Variance B u := by
  rw [← ch10_complex_norm_parts]
  exact ch10_cauchy_schwarz _ _

/-- Robertson の二乗形。規格化を課せば物理的な分散。 -/
theorem ch10_robertson {I : Type} [Fintype I]
    (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (hA : Ch10Symmetric A) (hB : Ch10Symmetric B) (u : TemporalAmplitude I) :
    (ch10CommExpectation A B u).im^2 / 4 ≤ ch10Variance A u * ch10Variance B u := by
  rw [ch10_comm_im A B hA hB u]
  have h := ch10_schrodinger_bound A B u
  nlinarith [sq_nonneg (temporalInner (ch10Centered A u) (ch10Centered B u)).re]

/-- 標準の下限は交換子期待値が iℏ になる状態に限る。
    有限次元の全状態に CCR を課すものではない。 -/
theorem ch10_hbar_bound_of_expectation {I : Type} [Fintype I]
    (b : ModelParameters) (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (hA : Ch10Symmetric A) (hB : Ch10Symmetric B) (u : TemporalAmplitude I)
    (hc : (ch10CommExpectation A B u).im = b.hbar) :
    b.hbar^2/4 ≤ ch10Variance A u * ch10Variance B u := by
  have h := ch10_robertson A B hA hB u
  rwa [hc] at h

/-- 標準偏差の積の形。非負の平方根を用いる。 -/
theorem ch10_hbar_stddev_bound {I : Type} [Fintype I]
    (b : ModelParameters) (A B : TemporalAmplitude I →ₗ[ℂ] TemporalAmplitude I)
    (hA : Ch10Symmetric A) (hB : Ch10Symmetric B) (u : TemporalAmplitude I)
    (hc : (ch10CommExpectation A B u).im = b.hbar) :
    b.hbar/2 ≤ Real.sqrt (ch10Variance A u) * Real.sqrt (ch10Variance B u) := by
  have h := ch10_hbar_bound_of_expectation b A B hA hB u hc
  have hs : (Real.sqrt (ch10Variance A u) * Real.sqrt (ch10Variance B u))^2 =
      ch10Variance A u * ch10Variance B u := by
    rw [mul_pow, Real.sq_sqrt (ch10_variance_nonneg A u),
      Real.sq_sqrt (ch10_variance_nonneg B u)]
  have hp : 0 ≤ Real.sqrt (ch10Variance A u) * Real.sqrt (ch10Variance B u) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_contra! hn
  have hh := b.hbar_pos
  have hz := mul_pos (sub_pos.mpr hn)
    (show 0 < b.hbar/2 + Real.sqrt (ch10Variance A u) * Real.sqrt (ch10Variance B u) by linarith)
  nlinarith

/-- 抽象的な Hilbert 空間でも中心化された作用ベクトルが存在すれば同じ下限。
    これは非有界演算子の定義域や物理同定を保証しない。 -/
theorem ch10_hilbert_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (h : ℝ) (hc : (inner ℂ x y).im = h/2) :
    h^2/4 ≤ ‖x‖^2*‖y‖^2 := by
  have hi := ch10_im_sq_le_norm_sq (inner ℂ x y)
  have hn := norm_inner_le_norm (𝕜 := ℂ) x y
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow] at hs
  rw [hc] at hi
  nlinarith

/-! ## 10.3　第九章の二モード観測への具体的適用 -/

def ch10ZLinear : TemporalAmplitude (Fin 2) →ₗ[ℂ] TemporalAmplitude (Fin 2) where
  toFun := ch9Z
  map_add' := by intro u v; funext i; fin_cases i <;> norm_num [ch9Z, Pi.add_apply] <;> ring
  map_smul' := by intro c u; funext i; fin_cases i <;> norm_num [ch9Z, Pi.smul_apply, smul_eq_mul] <;> ring

def ch10XLinear : TemporalAmplitude (Fin 2) →ₗ[ℂ] TemporalAmplitude (Fin 2) where
  toFun := ch9X
  map_add' := by intro u v; funext i; fin_cases i <;> norm_num [ch9X, Pi.add_apply]
  map_smul' := by intro c u; funext i; fin_cases i <;> norm_num [ch9X, Pi.smul_apply]

theorem ch10_z_symmetric : Ch10Symmetric ch10ZLinear := by
  intro u v
  change temporalInner (ch9Z u) v = temporalInner u (ch9Z v)
  norm_num [temporalInner, Fin.sum_univ_two, ch9Z, star_neg] <;> ring

theorem ch10_x_symmetric : Ch10Symmetric ch10XLinear := by
  intro u v
  change temporalInner (ch9X u) v = temporalInner u (ch9X v)
  norm_num [temporalInner, Fin.sum_univ_two, ch9X] <;> ring

theorem ch10_zx_robertson (u : TemporalAmplitude (Fin 2)) :
    (ch10CommExpectation ch10ZLinear ch10XLinear u).im^2/4 ≤
      ch10Variance ch10ZLinear u * ch10Variance ch10XLinear u :=
  ch10_robertson _ _ ch10_z_symmetric ch10_x_symmetric u

/-- 非可換でも、交換子期待値が零になる状態がある。 -/
theorem ch10_zx_zero_comm_expectation :
    ch10CommExpectation ch10ZLinear ch10XLinear ch5Input = 0 := by
  change temporalInner ch5Input (ch9Z (ch9X ch5Input)) -
    temporalInner ch5Input (ch9X (ch9Z ch5Input)) = 0
  norm_num [temporalInner, Fin.sum_univ_two, ch9Z, ch9X, ch5Input]

/-- 位相差を持つ規格化状態。実数振幅の交換チャネルと区別する。 -/
def ch10PhaseState : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then ((3/5 : ℝ) : ℂ) else ((4/5 : ℝ) : ℂ)*Complex.I

theorem ch10_phase_state_normalized : IsNormalized ch10PhaseState := by
  change totalWeight ch10PhaseState = 1
  norm_num [totalWeight, bornWeight, Fin.sum_univ_two, ch10PhaseState, norm_mul, Complex.norm_real]

theorem ch10_zx_nonzero_comm_expectation :
    (ch10CommExpectation ch10ZLinear
      ch10XLinear ch10PhaseState).im = 48/25 := by
  let a : ℝ := 3/5
  let b : ℝ := 4/5

  have h0 : ch10PhaseState 0 = (a : ℂ) := by
    norm_num [ch10PhaseState, a]

  have h1 : ch10PhaseState 1 =
      (b : ℂ) * Complex.I := by
    norm_num [ch10PhaseState, b]

  have hz0 :
      ch9Z (ch9X ch10PhaseState) 0 =
        (b : ℂ) * Complex.I := by
    norm_num [ch9Z, ch9X, ch10PhaseState, b]

  have hz1 :
      ch9Z (ch9X ch10PhaseState) 1 =
        -(a : ℂ) := by
    norm_num [ch9Z, ch9X, ch10PhaseState, a]

  have hx0 :
      ch9X (ch9Z ch10PhaseState) 0 =
        -((b : ℂ) * Complex.I) := by
    norm_num [ch9Z, ch9X, ch10PhaseState, b]

  have hx1 :
      ch9X (ch9Z ch10PhaseState) 1 =
        (a : ℂ) := by
    norm_num [ch9Z, ch9X, ch10PhaseState, a]

  have ha : star (a : ℂ) = (a : ℂ) := by
    simp

  have hb : star (b : ℂ) = (b : ℂ) := by
    simp

  have hI : star Complex.I = -Complex.I := by
    simp [Complex.star_def]

  change
    (temporalInner ch10PhaseState
      (ch9Z (ch9X ch10PhaseState)) -
     temporalInner ch10PhaseState
      (ch9X (ch9Z ch10PhaseState))).im = 48/25

  simp only [temporalInner, Fin.sum_univ_two,
    h0, h1, hz0, hz1, hx0, hx1,
    star_mul, ha, hb, hI]

  norm_num [Complex.mul_re, Complex.mul_im,
    Complex.add_im, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, a, b] <;> ring

theorem ch10_phase_state_bound :
    (576/625 : ℝ) ≤ ch10Variance ch10ZLinear ch10PhaseState *
      ch10Variance ch10XLinear ch10PhaseState := by
  have h := ch10_zx_robertson ch10PhaseState
  rw [ch10_zx_nonzero_comm_expectation] at h
  norm_num at h
  exact h

/-! ## 10.4　最近接差分のスカラー連続極限
格子の波数 k を固定したときの λ(a,k)。a=0 では連続拡張を用いる。
有限格子の許容波数列が k へ近づくかは周期長と境界条件に依存する。 -/

def ch10SymbolExtended (a k : ℝ) : ℝ := k^2 * (Real.sinc (a*k/2))^2

theorem ch10_symbol_at_zero (k : ℝ) : ch10SymbolExtended 0 k = k^2 := by
  simp [ch10SymbolExtended]

theorem ch10_symbol_nonneg (a k : ℝ) : 0 ≤ ch10SymbolExtended a k := by
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem ch10_symbol_continuous (k : ℝ) : Continuous (fun a => ch10SymbolExtended a k) := by
  unfold ch10SymbolExtended
  exact continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop : Continuous (fun a : ℝ => a*k/2))).pow 2)

theorem ch10_symbol_limit (k : ℝ) :
    Tendsto (fun a => ch10SymbolExtended a k) (𝓝 0) (𝓝 (k^2)) := by
  have h : Tendsto (fun a => ch10SymbolExtended a k) (𝓝 0)
      (𝓝 (ch10SymbolExtended 0 k)) := (ch10_symbol_continuous k).continuousAt
  rwa [ch10_symbol_at_zero] at h

theorem ch10_symbol_eq_difference (a k : ℝ) (ha : a ≠ 0) :
    ch10SymbolExtended a k = 4*(Real.sin (a*k/2))^2/a^2 := by
  by_cases hk : k = 0
  · simp [ch10SymbolExtended, hk]
  · have h : a*k/2 ≠ 0 := div_ne_zero (mul_ne_zero ha hk) (by norm_num)
    rw [ch10SymbolExtended, Real.sinc_of_ne_zero h]
    field_simp [ha, hk] <;> ring

/-- 第四章の複素離散記号との厳密な接続。 -/
theorem ch10_symbol_ch4 (a k : ℝ) (ha : a ≠ 0) :
    ch4LaplacianSymbol a (phase (a*k)) = (ch10SymbolExtended a k : ℂ) := by
  rw [ch4_laplacian_symbol_sine, ch10_symbol_eq_difference a k ha]

/-- 未拡張の差分記号そのものは a=0 を除く近傍で収束する。 -/
theorem ch10_difference_limit (k : ℝ) :
    Tendsto (fun a : ℝ => 4*(Real.sin (a*k/2))^2/a^2)
      (𝓝[≠] 0) (𝓝 (k^2)) := by
  have h : Tendsto (fun a : ℝ => ch10SymbolExtended a k) (𝓝[≠] 0) (𝓝 (k^2)) :=
    (ch10_symbol_limit k).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact ch10_symbol_eq_difference a k (by simpa using ha)

/-- 固定された長さと波数整数を選べば、第4章の固有値表示を接続できる。
    格子間隔 a と周期長 a*(n+1) の関係を明示する。 -/
theorem ch10_grid_symbol (n : ℕ) (a : ℝ) (ha : a ≠ 0) (j : Fin (n+1)) :
    ch4LaplacianSymbol a (ch4Root n ^ j.val) =
      (ch10SymbolExtended a (2*Real.pi*(j.val : ℝ)/(a*((n+1 : ℕ) : ℝ))) : ℂ) := by
  have hN : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [ch4_fourier_symbol_sine, ch10_symbol_eq_difference _ _ ha]
  have he : a*(2*Real.pi*(j.val : ℝ)/(a*((n+1 : ℕ) : ℝ)))/2 =
      Real.pi*(j.val : ℝ)/((n+1 : ℕ) : ℝ) := by
    field_simp [ha, hN] <;> ring
  rw [he]

/-- 周期長 L を固定した格子幅と、固定モード整数 m の有限ラベル。 -/
def ch10Spacing (L : ℝ) (n : ℕ) : ℝ := L / ((n+1 : ℕ) : ℝ)

def ch10FixedMode (m n : ℕ) : Fin (n+1) :=
  ⟨m % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem ch10_spacing_limit (L : ℝ) :
    Tendsto (ch10Spacing L) atTop (𝓝 0) := by
  have h :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1))
        atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat

  have he :
      ch10Spacing L =
        (fun n : ℕ => L * ((n : ℝ)+1)⁻¹) := by
    funext n
    simp [ch10Spacing, Nat.cast_add, div_eq_mul_inv]

  rw [he]
  simpa [div_eq_mul_inv] using h.const_mul L

/-- 周期長を固定し n→∞ とすると、各固定モードの有限格子固有値の実部が
    (2πm/L)^2 に収束する。全スペクトルの一様収束は主張しない。 -/
theorem ch10_fixed_mode_limit (L : ℝ) (hL : 0 < L) (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (ch4LaplacianSymbol (ch10Spacing L n) (ch4Root n ^ (ch10FixedMode m n).val)).re)
      atTop (𝓝 ((2*Real.pi*(m : ℝ)/L)^2)) := by
  let k : ℝ := 2*Real.pi*(m : ℝ)/L
  have ht := (ch10_symbol_limit k).comp (ch10_spacing_limit L)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  have hN : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ha : ch10Spacing L n ≠ 0 := div_ne_zero (ne_of_gt hL) hN
  have hm : (ch10FixedMode m n).val = m := by
    exact Nat.mod_eq_of_lt (by omega)
  change ch10SymbolExtended (ch10Spacing L n) k = _
  rw [ch10_grid_symbol n _ ha, Complex.ofReal_re, hm]
  have he : ch10Spacing L n * ((n+1 : ℕ) : ℝ) = L := by
    unfold ch10Spacing
    field_simp [hN]
  rw [he]

/-! ## 10.5　連続 Weyl 関係の比較用関数表現
これは全関数上の代数的モデルであり、L² の物理状態空間とは未同定。
連続性は点ごとの連続性に限定する（強連続性ではない）。 -/

abbrev Ch10ComparisonWave := Vec3 → ℂ

def ch10Translate (a : Vec3) (f : Ch10ComparisonWave) : Ch10ComparisonWave :=
  fun x => f (x+a)

def ch10Boost (b : ModelParameters) (p : Vec3) (f : Ch10ComparisonWave) : Ch10ComparisonWave :=
  fun x => phase (dot3 p x/b.hbar)*f x

theorem ch10_translate_zero (f : Ch10ComparisonWave) : ch10Translate 0 f = f := by
  funext x; simp [ch10Translate]

theorem ch10_translate_add (a c : Vec3) (f : Ch10ComparisonWave) :
    ch10Translate (a+c) f = ch10Translate a (ch10Translate c f) := by
  funext x
  unfold ch10Translate
  rw [add_assoc]

theorem ch10_translate_inverse (a : Vec3) (f : Ch10ComparisonWave) :
    ch10Translate (-a) (ch10Translate a f) = f := by
  rw [← ch10_translate_add, neg_add_cancel, ch10_translate_zero]

theorem ch10_boost_zero (b : ModelParameters) (f : Ch10ComparisonWave) : ch10Boost b 0 f = f := by
  funext x; simp [ch10Boost, dot3_zero_left, phase]

theorem ch10_boost_add (b : ModelParameters) (p q : Vec3) (f : Ch10ComparisonWave) :
    ch10Boost b (p+q) f = ch10Boost b p (ch10Boost b q f) := by
  funext x
  unfold ch10Boost
  rw [dot3_add_left, add_div, phase_add, mul_assoc]

theorem ch10_boost_inverse (b : ModelParameters) (p : Vec3) (f : Ch10ComparisonWave) :
    ch10Boost b (-p) (ch10Boost b p f) = f := by
  rw [← ch10_boost_add, neg_add_cancel, ch10_boost_zero]

theorem ch10_continuous_weyl (b : ModelParameters) (a p : Vec3) (f : Ch10ComparisonWave) :
    ch10Translate a (ch10Boost b p f) =
      fun x => phase (dot3 p a/b.hbar)*ch10Boost b p (ch10Translate a f) x := by
  funext x
  unfold ch10Translate ch10Boost
  rw [dot3_add_right, add_div, phase_add]
  ring

theorem ch10_boost_probability (b : ModelParameters) (p x : Vec3) (f : Ch10ComparisonWave) :
    ‖ch10Boost b p f x‖^2 = ‖f x‖^2 := by
  simp [ch10Boost, phase_norm]

theorem ch10_translate_probability (a x : Vec3) (f : Ch10ComparisonWave) :
    ‖ch10Translate a f x‖^2 = ‖f (x+a)‖^2 := rfl

/-- 位置変位パラメータについての点ごとの連続性。 -/
theorem ch10_translate_pointwise_continuous (f : Ch10ComparisonWave) (hf : Continuous f)
    (x : Vec3) : Continuous (fun a : Vec3 => ch10Translate a f x) := by
  change Continuous (fun a : Vec3 => f (x+a))
  exact hf.comp (continuous_const.add continuous_id)

/-- 位相操作のパラメータについての点ごとの連続性。 -/
theorem ch10_boost_pointwise_continuous (b : ModelParameters) (f : Ch10ComparisonWave)
    (x : Vec3) : Continuous (fun p : Vec3 => ch10Boost b p f x) := by
  unfold ch10Boost phase dot3
  fun_prop

/-! ## 10.6　微分可能な一次元比較関数での CCR
Xf=x f, Pf=-iℏ f'。deriv は全関数に定義されるが、微分可能性を仮定しなければ
物理的な微分作用素の意味を持たない。ここでは共通定義域での点ごとの式。
L² の非有界自己共役作用素や閉包はまだ構成しない。 -/

def ch10Position1 (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ)*f x

def ch10Momentum1 (b : ModelParameters) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => -Complex.I*(b.hbar : ℂ)*deriv f x

theorem ch10_position_deriv
    (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (ch10Position1 f)
      (f x + (x : ℂ) * deriv f x) x := by
  have h :=
    (hasDerivAt_id x).ofReal_comp.mul hf.hasDerivAt

  convert h using 1 <;>
    first
    | (funext y; simp [ch10Position1, Pi.mul_apply])
    | (simp [ch10Position1] <;> ring)

theorem ch10_position_momentum_ccr (b : ModelParameters) (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    ch10Position1 (ch10Momentum1 b f) x - ch10Momentum1 b (ch10Position1 f) x =
      Complex.I*(b.hbar : ℂ)*f x := by
  unfold ch10Position1 ch10Momentum1
  change (x : ℂ)*(-Complex.I*(b.hbar : ℂ)*deriv f x) -
    (-Complex.I*(b.hbar : ℂ)*deriv (ch10Position1 f) x) = _
  rw [(ch10_position_deriv f x hf).deriv]
  ring

/-! ## 10.7　連続表現の物理的橋渡し仕様
物理的状態・変位・ブーストと候補関数表現との対応を検査する。
以下の Prop は公理・存在定理ではない。定義しただけで成立しない。
有限格子の埋め込みと収束は、別途共通ノルム空間・稠密部分空間等が必要。
-/

def Ch10PhysicalRepresentationGoal {S : Type} (b : ModelParameters)
    (physical : S → Prop) (clock : S → ℝ) (repr : S → Ch10ComparisonWave)
    (target : Ch10ComparisonWave → Prop) (shift boost : Vec3 → S → S) : Prop :=
  (∃ s, physical s) ∧
  (∀ s, physical s → target (repr s)) ∧
  (∀ f, target f → ∃ s, physical s ∧ repr s = f) ∧
  (∃ f g, target f ∧ target g ∧ ∃ x, ‖f x‖^2 ≠ ‖g x‖^2) ∧
  Ch7FixedReadAction clock shift ∧ Ch7FixedReadAction clock boost ∧
  ∀ a s, physical s → physical (shift a s) ∧ physical (boost a s) ∧
    repr (shift a s) = ch10Translate a (repr s) ∧
    repr (boost a s) = ch10Boost b a (repr s)

/-- 連続極限での作用素整合の仕様。埋め込み j と共通ノルム空間 H を指定し、
    近似入力 u_n に対する作用後の強い収束を要求する。
    スカラー記号の収束だけからは導けない。 -/
def Ch10OperatorLimitGoal (H : Type) [NormedAddCommGroup H]
    (j : (n : ℕ) → TemporalAmplitude (Fin (n+1)) → H)
    (A : (n : ℕ) → TemporalAmplitude (Fin (n+1)) → TemporalAmplitude (Fin (n+1)))
    (B : H → H) (domain : H → Prop) : Prop :=
  (∃ x, domain x ∧ x ≠ 0) ∧
  ∀ x, domain x → ∃ u : (n : ℕ) → TemporalAmplitude (Fin (n+1)),
    Tendsto (fun n => j n (u n)) atTop (𝓝 x) ∧
    Tendsto (fun n => j n (A n (u n))) atTop (𝓝 (B x))

/-- 限定的統合：有限時間側の不確定性と差分記号の収束を同時に記録する。
    同一の連続物理模型に対する再構成定理ではない。 -/
theorem ch10_continuum_certificate (b : ModelParameters) :
    (∀ u : TemporalAmplitude (Fin 2),
      (ch10CommExpectation ch10ZLinear ch10XLinear u).im^2/4 ≤
        ch10Variance ch10ZLinear u * ch10Variance ch10XLinear u) ∧
    IsNormalized ch10PhaseState ∧
    (576/625 : ℝ) ≤ ch10Variance ch10ZLinear ch10PhaseState *
      ch10Variance ch10XLinear ch10PhaseState :=
  ⟨ch10_zx_robertson, ch10_phase_state_normalized, ch10_phase_state_bound⟩

theorem ch10_limit_weyl_certificate (b : ModelParameters) :
    (∀ k : ℝ, Tendsto (fun a : ℝ => 4*(Real.sin (a*k/2))^2/a^2)
      (𝓝[≠] 0) (𝓝 (k^2))) ∧
    (∀ a p : Vec3, ∀ f : Ch10ComparisonWave,
      ch10Translate a (ch10Boost b p f) =
        fun x => phase (dot3 p a/b.hbar)*ch10Boost b p (ch10Translate a f) x) ∧
    (∀ f : ℝ → ℂ, ∀ x, DifferentiableAt ℝ f x →
      ch10Position1 (ch10Momentum1 b f) x - ch10Momentum1 b (ch10Position1 f) x =
        Complex.I*(b.hbar : ℂ)*f x) :=
  ⟨ch10_difference_limit, ch10_continuous_weyl b, ch10_position_momentum_ccr b⟩

/-! ## 10.8　公理依存監査（実行後に確認する） -/

#print axioms ch10_hilbert_inner
#print axioms ch10_hilbert_norm_sq
#print axioms ch10_cauchy_schwarz
#print axioms ch10_symmetric_expectation_real
#print axioms ch10_centered_im
#print axioms ch10_variance_formula
#print axioms ch10_comm_im
#print axioms ch10_schrodinger_bound
#print axioms ch10_robertson
#print axioms ch10_hbar_bound_of_expectation
#print axioms ch10_hbar_stddev_bound
#print axioms ch10_hilbert_bound
#print axioms ch10_z_symmetric
#print axioms ch10_x_symmetric
#print axioms ch10_zx_robertson
#print axioms ch10_zx_zero_comm_expectation
#print axioms ch10_phase_state_normalized
#print axioms ch10_zx_nonzero_comm_expectation
#print axioms ch10_phase_state_bound
#print axioms ch10_symbol_continuous
#print axioms ch10_symbol_limit
#print axioms ch10_symbol_ch4
#print axioms ch10_difference_limit
#print axioms ch10_grid_symbol
#print axioms ch10_fixed_mode_limit
#print axioms ch10_translate_inverse
#print axioms ch10_boost_inverse
#print axioms ch10_continuous_weyl
#print axioms ch10_translate_pointwise_continuous
#print axioms ch10_boost_pointwise_continuous
#print axioms ch10_position_deriv
#print axioms ch10_position_momentum_ccr
#print axioms ch3_finite_physical_ccr_impossible
#print axioms ch10_continuum_certificate
#print axioms ch10_limit_weyl_certificate

end TemporalReconstruction
