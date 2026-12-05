module

public import PhaseSpace.Ch05_ConstrainedDynamics

/-!
# 第二部　時間的構造と古典時計の構成
# 第六章　古典時計と観測エネルギーの抽出
## 十二次元拡張相空間における量子力学の幾何学的再構成

想定環境：Lean 4.37.0-rc1 / 対応 Mathlib。
第一〜第五章を継承する。本ファイルの実コンパイルは未確認。

### 継承する物理的入力と本章の追加構成条件
F1–F4, B1–B4, G1–G3 および第五章の有限チャネル構成を継承する。
R1. 時間側の自由度を時計 C と対象 S に分け、有限直交モードの複合振幅を用いる。
    これは全ての時間的自由度が必ずこのように分解できるという主張ではない。
R2. 対角的な全保存量 Q の固定セクターを比較する。対応するモードの共役量を
    e_i（対象）と k_i（時計）とし、e_i+k_i=Q を補完スペクトルとする。
    非零係数に必要な条件と、全モードで成立する十分条件を区別する。
R3. 時計候補の読出しは、時計ベクトルとの部分内積（Born型測定）を採用する。
    読出しの規格化と測定全体の完全性を区別する。連続ラベルの各読みは
    自動的に連続POVMを与えない。二結果の完全な有限例を別途構成する。
R4. 幾何学的時計候補として T の単位方向への射影を比較する。時計方向 n の
    選択や、射影・ノルムのどちらが観測エネルギーかは基礎仮定に追加しない。

### 証明範囲
局所的時計射影の較正、時計固定の横方向、時間的並進生成子候補との対応、
固定全保存量の相関状態、部分内積による時計条件付き振幅、規格化・確率、
補完スペクトルからの条件付き位相と成分ごとのSchrödinger型方程式、
全体位相の消去、有限二結果測定の完全性、第五章の交換チャネルへの適用、
周期時計の大域的単調性の障害、エネルギー読出しの非一意性。

ここで τ は測定ラベル・並進パラメータであって、外部古典時間を導入しない。
ただし、τ が物理的時計であること、時計精度・順序・記録の成立、局所相互作用による
時計測定の実装、全連続POVM、有限時計から実用的な古典時計への極限、
エントロピー増大の一般的な証明は行わない。特に、固定全保存量から時計の選択が
一意に決まるという主張はしない。空間波動関数や空間CCRも導入しない。

実行：lake build +PhaseSpace.Ch06_RelationalClock
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 6.1　幾何学的な時計候補・較正・内部方向 -/

/-- 単位方向 n に沿う時計候補。物理的な測定との同定は別条件。 -/
def Ch6UnitDirection (n : Vec3) : Prop := normSquared n = 1

theorem ch6_axis_unit (a : Fin 3) : Ch6UnitDirection (axis a) := by
  change dot3 (axis a) (axis a) = 1
  rw [dot3_axis] <;> simp

theorem ch6_clock_increment (n T d : Vec3) :
    clockProjection n (T+d) - clockProjection n T = dot3 n d := by
  unfold clockProjection
  rw [dot3_add_right]
  ring

theorem ch6_clock_fixed_iff (n T d : Vec3) :
    clockProjection n (T+d) = clockProjection n T ↔ dot3 n d = 0 := by
  have h := ch6_clock_increment n T d
  constructor <;> intro hh <;> linarith

/-- 単位方向に沿う変位 s n の時計読みはちょうど s だけ進む。 -/
theorem ch6_clock_calibration (n T : Vec3) (hn : Ch6UnitDirection n) (s : ℝ) :
    clockProjection n (T+s • n) = clockProjection n T + s := by
  change dot3 n n = 1 at hn
  unfold clockProjection
  rw [dot3_add_right, dot3_smul_right, hn, mul_one]

/-- この経路に沿った狭義単調性。物理過程がこの経路を辿るかは未証明。 -/
theorem ch6_clock_path_strictMono (n T : Vec3) (hn : Ch6UnitDirection n) :
    StrictMono (fun s : ℝ => clockProjection n (T+s • n)) := by
  intro s t hst
  change clockProjection n (T+s • n) < clockProjection n (T+t • n)
  rw [ch6_clock_calibration n T hn s, ch6_clock_calibration n T hn t]
  linarith

def ch6TransversePart (n d : Vec3) : Vec3 := d - (dot3 n d) • n

theorem ch6_dot_sub_right (n u v : Vec3) : dot3 n (u-v) = dot3 n u - dot3 n v := by
  simp [dot3, Pi.sub_apply] <;> ring

theorem ch6_transverse_orthogonal (n d : Vec3) (hn : Ch6UnitDirection n) :
    dot3 n (ch6TransversePart n d) = 0 := by
  change dot3 n n = 1 at hn
  unfold ch6TransversePart
  rw [ch6_dot_sub_right, dot3_smul_right, hn, mul_one, sub_self]

theorem ch6_transverse_decomposition (n d : Vec3) :
    d = (dot3 n d) • n + ch6TransversePart n d := by
  unfold ch6TransversePart
  abel

theorem ch6_transverse_keeps_clock (n T d : Vec3) (hn : Ch6UnitDirection n) :
    clockProjection n (T + ch6TransversePart n d) = clockProjection n T :=
  (ch6_clock_fixed_iff n T _).mpr (ch6_transverse_orthogonal n d hn)

/-- 第四章の方向別生成子候補と、時計方向への射影の関係。 -/
theorem ch6_projection_generator {I : Type} (E : I → EnergyVector) (n : Vec3)
    (u : TemporalAmplitude I) :
    ch4DirectionalEnergy E n u = ch5DiagonalAction (fun i => energyProjection n (E i)) u := by
  funext i
  change (dot3 (E i) n : ℂ) * u i = (dot3 n (E i) : ℂ) * u i
  rw [dot3_comm (E i) n]

/-- 時計の固定下で内部方向の位相を比較できることは、実際の空間干渉とは異なる。 -/
theorem ch6_clock_fixed_axis (T : Vec3) (s : ℝ) :
    clockProjection (axis 0) (T+s • axis 1) = clockProjection (axis 0) T := by
  apply (ch6_clock_fixed_iff _ _ _).mpr
  rw [dot3_smul_right, dot3_axis] <;> norm_num

/-! ## 6.2　固定全保存量の相関状態
時計・対象は時間側の二部分系。空間波動関数を導入していない。
有限ラベル I を二部分系に用い、対角の対応 i↔i を選ぶ。
物理的な分解と対応が自然に選ばれることは未証明。 -/

/-- Ψ_{ji}=δ_{ji}u_i。時計のラベルが先、対象のラベルが後。 -/
def ch6History {I : Type} (u : TemporalAmplitude I) : I → I → ℂ := by
  classical
  exact fun j i => if j = i then u i else 0

def ch6JointAmplitude {I : Type} (u : TemporalAmplitude I) : TemporalAmplitude (I × I) :=
  fun ji => ch6History u ji.1 ji.2

def ch6JointWeight {I : Type} [Fintype I] (Ψ : I → I → ℂ) : ℝ :=
  ∑ i, totalWeight (fun j => Ψ j i)

theorem ch6_history_weight {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    ch6JointWeight (ch6History u) = totalWeight u := by
  classical
  unfold ch6JointWeight totalWeight
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j : I, bornWeight (fun j => ch6History u j i) j) =
        ∑ j : I, (if j = i then bornWeight u i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [bornWeight, ch6History, hj]
    _ = _ := by simp

/-- 全保存量からのずれ。第五章の対角制約作用を利用する。 -/
def ch6TotalConstraint {I : Type} (e k : I → ℝ) (Q : ℝ) (ji : I × I) : ℝ :=
  e ji.2 + k ji.1 - Q

def Ch6Complementary {I : Type} (e k : I → ℝ) (Q : ℝ) : Prop :=
  ∀ i, e i + k i = Q

def ch6ComplementEnergy {I : Type} (Q : ℝ) (e : I → ℝ) : I → ℝ :=
  fun i => Q - e i

theorem ch6_complement_exists {I : Type} (Q : ℝ) (e : I → ℝ) :
    Ch6Complementary e (ch6ComplementEnergy Q e) Q := by
  intro i
  change e i + (Q-e i) = Q
  ring

theorem ch6_complement_unique {I : Type} (e k : I → ℝ) (Q : ℝ)
    (hc : Ch6Complementary e k Q) : k = ch6ComplementEnergy Q e := by
  funext i
  change k i = Q-e i
  have hi := hc i
  linarith

/-- 非零の対応モードに補完条件が必要十分。ゼロ係数のモードには要求しない。 -/
theorem ch6_history_kernel_iff {I : Type} (e k : I → ℝ) (Q : ℝ)
    (u : TemporalAmplitude I) :
    ch5DiagonalAction (ch6TotalConstraint e k Q) (ch6JointAmplitude u) = 0 ↔
      ∀ i, u i ≠ 0 → e i + k i = Q := by
  classical
  rw [ch5_diagonal_kernel_iff]
  constructor
  · intro h i hui
    by_contra hne
    have hq : ch6TotalConstraint e k Q (i,i) ≠ 0 := by
      change e i + k i - Q ≠ 0
      exact sub_ne_zero.mpr hne
    have hz := h (i,i) hq
    apply hui
    simpa [ch6JointAmplitude, ch6History] using hz
  · intro h ji hq
    rcases ji with ⟨j,i⟩
    by_cases hj : j = i
    · subst j
      have hu : u i = 0 := by
        by_contra hne
        apply hq
        change e i + k i - Q = 0
        rw [h i hne, sub_self]
      simp [ch6JointAmplitude, ch6History, hu]
    · simp [ch6JointAmplitude, ch6History, hj]

theorem ch6_history_kernel {I : Type} (e k : I → ℝ) (Q : ℝ)
    (hc : Ch6Complementary e k Q) (u : TemporalAmplitude I) :
    ch5DiagonalAction (ch6TotalConstraint e k Q) (ch6JointAmplitude u) = 0 :=
  (ch6_history_kernel_iff e k Q u).mpr (fun i _ => hc i)

/-- 補完スペクトルを仮定する場合の全体系の共通位相。 -/
theorem ch6_history_global_phase {I : Type} (b : ModelParameters) (e k : I → ℝ)
    (Q t : ℝ) (hc : Ch6Complementary e k Q) (u : TemporalAmplitude I) :
    ∀ j i, phase (-(e i+k j)*t/b.hbar) * ch6History u j i =
      phase (-Q*t/b.hbar) * ch6History u j i := by
  classical
  intro j i
  by_cases hj : j = i
  · subst j
    rw [hc i]
  · simp [ch6History, hj]

/-! ## 6.3　時計測定と条件付き振幅
部分内積はBorn型の読出し候補。読み τ は時計ベクトルのラベルである。
時計ベクトルの規格化、全測定の完全性、実際の測定操作は区別する。 -/

/-- 時計ベクトル c の bra を相関状態に縮約する。 -/
def ch6Contract {I : Type} [Fintype I] (c : TemporalAmplitude I)
    (Ψ : I → I → ℂ) : TemporalAmplitude I :=
  fun i => temporalInner c (fun j => Ψ j i)

theorem ch6_contract_matched {I : Type} [Fintype I] (c u : TemporalAmplitude I)
    (i : I) : ch6Contract c (ch6History u) i = star (c i) * u i := by
  classical
  unfold ch6Contract temporalInner
  calc
    (∑ j : I, star (c j) * ch6History u j i) =
        ∑ j : I, (if j = i then star (c i) * u i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [ch6History, hj]
    _ = _ := by simp

/-- 位相符号を時計ket側で明示する。r は測定ベクトルのスケール。 -/
def ch6ClockKet {I : Type} (b : ModelParameters) (k : I → ℝ) (r τ : ℝ) :
    TemporalAmplitude I := fun i => star ((r : ℂ) * phase (k i*τ/b.hbar))

def ch6Read {I : Type} [Fintype I] (b : ModelParameters) (k : I → ℝ)
    (r τ : ℝ) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  ch6Contract (ch6ClockKet b k r τ) (ch6History u)

theorem ch6_read_formula {I : Type} [Fintype I] (b : ModelParameters) (k : I → ℝ)
    (r τ : ℝ) (u : TemporalAmplitude I) (i : I) :
    ch6Read b k r τ u i = (r : ℂ) * phase (k i*τ/b.hbar) * u i := by
  unfold ch6Read
  rw [ch6_contract_matched]
  simp only [ch6ClockKet, star_star]

/-- 読出しの各モード重み。負の r は必要ないので非負に限定する。 -/
theorem ch6_read_mode_weight {I : Type} [Fintype I] (b : ModelParameters) (k : I → ℝ)
    (r τ : ℝ) (hr : 0 ≤ r) (u : TemporalAmplitude I) (i : I) :
    bornWeight (ch6Read b k r τ u) i = r^2 * bornWeight u i := by
  unfold bornWeight
  rw [ch6_read_formula]
  simp only [norm_mul, phase_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_one, mul_pow]

theorem ch6_read_weight {I : Type} [Fintype I] (b : ModelParameters) (k : I → ℝ)
    (r τ : ℝ) (hr : 0 ≤ r) (u : TemporalAmplitude I) :
    totalWeight (ch6Read b k r τ u) = r^2 * totalWeight u := by
  unfold totalWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ch6_read_mode_weight b k r τ hr u i

theorem ch6_clockKet_weight {I : Type} [Fintype I] (b : ModelParameters)
    (k : I → ℝ) (r τ : ℝ) (hr : 0 ≤ r) :
    totalWeight (ch6ClockKet b k r τ) = (Fintype.card I : ℝ) * r^2 := by
  unfold totalWeight
  calc
    _ = ∑ _i : I, r^2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [bornWeight, ch6ClockKet, norm_star, norm_mul, phase_norm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
    _ = _ := by simp [nsmul_eq_mul]

def ch6ClockScale (I : Type) [Fintype I] : ℝ := (Real.sqrt (Fintype.card I : ℝ))⁻¹

theorem ch6_clockScale_pos (I : Type) [Fintype I] [Nonempty I] : 0 < ch6ClockScale I := by
  have hc : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := I))
  exact inv_pos.mpr (Real.sqrt_pos.2 hc)

theorem ch6_clockScale_sq (I : Type) [Fintype I] [Nonempty I] :
    ch6ClockScale I ^ 2 = (Fintype.card I : ℝ)⁻¹ := by
  unfold ch6ClockScale
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem ch6_normalized_clockKet {I : Type} [Fintype I] [Nonempty I]
    (b : ModelParameters) (k : I → ℝ) (τ : ℝ) :
    IsNormalized (ch6ClockKet b k (ch6ClockScale I) τ) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α := I)))
  change totalWeight (ch6ClockKet b k (ch6ClockScale I) τ) = 1
  rw [ch6_clockKet_weight b k _ _ (ch6_clockScale_pos I).le,
    ch6_clockScale_sq I, mul_inv_cancel₀ hc]

/-- 規格化rank-one時計ベクトルへの一結果のBorn重み。
    任意の連続 τ を独立の完全測定結果と見なしてはならない。 -/
theorem ch6_clock_outcome_probability {I : Type} [Fintype I] [Nonempty I]
    (b : ModelParameters) (k : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I)
    (hu : IsNormalized u) :
    totalWeight (ch6Read b k (ch6ClockScale I) τ u) = (Fintype.card I : ℝ)⁻¹ := by
  change totalWeight u = 1 at hu
  rw [ch6_read_weight b k _ _ (ch6_clockScale_pos I).le, hu, mul_one, ch6_clockScale_sq I]

/-- 条件付き規格化振幅。測定ベクトルの係数 r を除いた代表を取る。 -/
def ch6Conditional {I : Type} [Fintype I] (b : ModelParameters) (k : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) : TemporalAmplitude I := ch6Read b k 1 τ u

theorem ch6_conditional_normalized {I : Type} [Fintype I] (b : ModelParameters)
    (k : I → ℝ) (τ : ℝ) (u : TemporalAmplitude I) (hu : IsNormalized u) :
    IsNormalized (ch6Conditional b k τ u) := by
  change totalWeight u = 1 at hu
  change totalWeight (ch6Read b k 1 τ u) = 1
  rw [ch6_read_weight b k 1 τ (by norm_num) u, hu] <;> norm_num

theorem ch6_conditional_renormalize {I : Type} [Fintype I] (b : ModelParameters)
    (k : I → ℝ) (r τ : ℝ) (hr : 0 < r) (u : TemporalAmplitude I) (i : I) :
    ch6Read b k r τ u i / (r : ℂ) = ch6Conditional b k τ u i := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  unfold ch6Conditional
  rw [ch6_read_formula, ch6_read_formula]
  push_cast
  field_simp [hr'] <;> ring

/-! ## 6.4　全保存量から条件付き発展を取り出す
時間パラメータ付き方程式は時計の読みを条件とした表示の帰結。
外部時間に従って全体系が変化しているという仮定は置かない。 -/

def ch6SystemAmplitude {I : Type} (b : ModelParameters) (e : I → ℝ) (τ : ℝ)
    (u : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => u i * phase (τ * (-e i/b.hbar))

theorem ch6_complementary_phase {I : Type} (b : ModelParameters) (e k : I → ℝ)
    (Q τ : ℝ) (hc : Ch6Complementary e k Q) (i : I) :
    phase (k i*τ/b.hbar) = phase (Q*τ/b.hbar) * phase (τ*(-e i/b.hbar)) := by
  rw [← phase_add]
  apply congrArg phase
  have hi := hc i
  have hk : k i = Q-e i := by linarith
  rw [hk]
  ring

theorem ch6_read_complement {I : Type} [Fintype I] (b : ModelParameters)
    (e k : I → ℝ) (Q τ : ℝ) (hc : Ch6Complementary e k Q) (u : TemporalAmplitude I) :
    ch6Conditional b k τ u = fun i => phase (Q*τ/b.hbar) * ch6SystemAmplitude b e τ u i := by
  funext i
  unfold ch6Conditional
  rw [ch6_read_formula, ch6_complementary_phase b e k Q τ hc i]
  simp only [ch6SystemAmplitude, Complex.ofReal_one, one_mul]
  ring

theorem ch6_system_mode_weight {I : Type} (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) (i : I) :
    bornWeight (ch6SystemAmplitude b e τ u) i = bornWeight u i := by
  simp [bornWeight, ch6SystemAmplitude, phase_norm]

theorem ch6_system_weight {I : Type} [Fintype I] (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) :
    totalWeight (ch6SystemAmplitude b e τ u) = totalWeight u := by
  unfold totalWeight
  apply Finset.sum_congr rfl
  intro i _
  exact ch6_system_mode_weight b e τ u i

theorem ch6_system_zero {I : Type} (b : ModelParameters) (e : I → ℝ)
    (u : TemporalAmplitude I) : ch6SystemAmplitude b e 0 u = u := by
  funext i
  simp [ch6SystemAmplitude, phase]

theorem ch6_system_compose {I : Type} (b : ModelParameters) (e : I → ℝ)
    (s t : ℝ) (u : TemporalAmplitude I) :
    ch6SystemAmplitude b e (s+t) u = ch6SystemAmplitude b e s (ch6SystemAmplitude b e t u) := by
  funext i
  simp only [ch6SystemAmplitude, add_mul, phase_add]
  ring

theorem ch6_globalPhase_outer {I : Type} (g : ℂ) (hg : ‖g‖ = 1)
    (u : TemporalAmplitude I) : ch2Outer (fun i => g * u i) = ch2Outer u := by
  funext i j
  change (g*u i)*star (g*u j) = u i*star (u j)
  rw [star_mul]
  calc
    _ = (g*star g)*(u i*star (u j)) := by ring
    _ = _ := by rw [ch2_mul_star_self, hg]; norm_num

/-- 全保存量に由来する共通位相を除いても同じ密度行列。 -/
theorem ch6_conditional_density {I : Type} [Fintype I] (b : ModelParameters)
    (e k : I → ℝ) (Q τ : ℝ) (hc : Ch6Complementary e k Q) (u : TemporalAmplitude I) :
    ch2Outer (ch6Conditional b k τ u) = ch2Outer (ch6SystemAmplitude b e τ u) := by
  rw [ch6_read_complement b e k Q τ hc u]
  exact ch6_globalPhase_outer _ (phase_norm _) _

/-- 系の条件付き位相の微分。第四章の連続指標の定理を使用する。 -/
theorem ch6_system_deriv {I : Type} (b : ModelParameters) (e : I → ℝ)
    (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => ch6SystemAmplitude b e t u i)
      ((Complex.I * ((-e i/b.hbar : ℝ) : ℂ)) * ch6SystemAmplitude b e τ u i) τ :=
  ch4_character_deriv (u i) (-e i/b.hbar) τ

/-- iℏ∂τ ψ_i=e_i ψ_i。空間Schrödinger方程式ではなく有限対角生成子の式。 -/
theorem ch6_system_schrodinger {I : Type} (b : ModelParameters) (e : I → ℝ)
    (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    Complex.I * (b.hbar : ℂ) * deriv (fun t : ℝ => ch6SystemAmplitude b e t u i) τ =
      ch5DiagonalAction e (ch6SystemAmplitude b e τ u) i := by
  have hh : (b.hbar : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt b.hbar_pos)
  have hcoef : Complex.I * (b.hbar : ℂ) * (Complex.I * ((-e i/b.hbar : ℝ) : ℂ)) =
      (e i : ℂ) := by
    push_cast
    calc
      _ = Complex.I^2 * (-(e i : ℂ)) := by field_simp [hh] <;> ring
      _ = _ := by rw [Complex.I_sq]; ring
  change Complex.I * (b.hbar : ℂ) * deriv (fun t : ℝ => ch6SystemAmplitude b e t u i) τ =
    (e i : ℂ) * ch6SystemAmplitude b e τ u i
  rw [(ch6_system_deriv b e u i τ).deriv, ← mul_assoc, hcoef]

/-- 位相の複素共役を、第一・第二章の指標と内積の性質から導く。 -/
theorem ch6_star_phase (s : ℝ) : star (phase s) = phase (-s) := by
  have hmul : phase s * phase (-s) = 1 := by
    rw [← phase_add, add_neg_cancel]
    simp [phase]
  have hs : phase s * star (phase s) = 1 := by
    rw [ch2_mul_star_self, phase_norm] <;> norm_num
  have hz : phase s ≠ 0 := by
    intro h
    have hn := phase_norm s
    rw [h, norm_zero] at hn
    norm_num at hn
  exact mul_left_cancel₀ hz (hs.trans hmul.symm)

/-- 相対位相を密度行列で記述する。共通位相の変化とは区別する。 -/
theorem ch6_system_outer_entry {I : Type} (b : ModelParameters) (e : I → ℝ)
    (τ : ℝ) (u : TemporalAmplitude I) (i j : I) :
    ch2Outer (ch6SystemAmplitude b e τ u) i j =
      phase ((e j-e i)*τ/b.hbar) * ch2Outer u i j := by
  change (u i * phase (τ*(-e i/b.hbar))) * star (u j * phase (τ*(-e j/b.hbar))) =
    phase ((e j-e i)*τ/b.hbar) * (u i * star (u j))
  rw [star_mul, ch6_star_phase]
  calc
    _ = (phase (τ*(-e i/b.hbar)) * phase (-(τ*(-e j/b.hbar)))) *
        (u i*star (u j)) := by ring
    _ = _ := by
      rw [← phase_add]
      have h : τ*(-e i/b.hbar) + -(τ*(-e j/b.hbar)) = (e j-e i)*τ/b.hbar := by ring
      rw [h]

/-! ## 6.5　有限時計測定の完全性
Parseval 型の分解を読出し族の完全性条件として明示する。
一般の有限・連続時計の完全性を仮定なしに主張しない。
二結果時計では完全性を具体的に証明する。 -/

def Ch6ClockResolution {I R : Type} [Fintype I] [Fintype R]
    (c : R → TemporalAmplitude I) : Prop :=
  ∀ v : TemporalAmplitude I, (∑ t, ‖temporalInner (c t) v‖^2) = totalWeight v

theorem ch6_resolution_probability {I R : Type} [Fintype I] [Fintype R]
    (c : R → TemporalAmplitude I) (hc : Ch6ClockResolution c) (Ψ : I → I → ℂ) :
    (∑ t, totalWeight (ch6Contract (c t) Ψ)) = ch6JointWeight Ψ := by
  change (∑ t : R, ∑ i : I, ‖temporalInner (c t) (fun j => Ψ j i)‖^2) =
    ∑ i : I, totalWeight (fun j => Ψ j i)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact hc (fun j => Ψ j i)

theorem ch6_resolution_history_probability {I R : Type} [Fintype I] [Fintype R]
    (c : R → TemporalAmplitude I) (hc : Ch6ClockResolution c) (u : TemporalAmplitude I)
    (hu : IsNormalized u) : (∑ t, totalWeight (ch6Contract (c t) (ch6History u))) = 1 := by
  rw [ch6_resolution_probability c hc, ch6_history_weight]
  exact hu

/-- 二つの完全な時計読出しの候補：(r,r),(r,-r)。 -/
def ch6BinaryKet (r : ℝ) (a : Fin 2) : TemporalAmplitude (Fin 2) :=
  fun j => if j = 0 then (r : ℂ) else if a = 0 then (r : ℂ) else -(r : ℂ)

theorem ch6_parallelogram (x y : ℂ) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
  have h : ((‖x+y‖^2 + ‖x-y‖^2 : ℝ) : ℂ) = ((2*(‖x‖^2+‖y‖^2) : ℝ) : ℂ) := by
    calc
      _ = (x+y)*star (x+y) + (x-y)*star (x-y) := by
        rw [Complex.ofReal_add, ch2_mul_star_self (x+y), ch2_mul_star_self (x-y)]
      _ = (2 : ℂ)*(x*star x+y*star y) := by
        simp only [star_add, star_sub]
        ring
      _ = _ := by
        rw [ch2_mul_star_self x, ch2_mul_star_self y, Complex.ofReal_mul,
          Complex.ofReal_add] <;> norm_num
  exact_mod_cast h

theorem ch6_binary_resolution (r : ℝ) (hr : 0 ≤ r) (hs : 2*r^2 = 1) :
    Ch6ClockResolution (ch6BinaryKet r) := by
  intro u
  have hp : temporalInner (ch6BinaryKet r 0) u = (r : ℂ)*(u 0+u 1) := by
    norm_num [temporalInner, ch6BinaryKet, Fin.sum_univ_two] <;> ring
  have hm : temporalInner (ch6BinaryKet r 1) u = (r : ℂ)*(u 0-u 1) := by
    norm_num [temporalInner, ch6BinaryKet, Fin.sum_univ_two] <;> ring
  rw [Fin.sum_univ_two, hp, hm]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]
  rw [← mul_add, ch6_parallelogram, ← mul_assoc, show r^2*2 = 1 by linarith, one_mul] <;>
    simp [totalWeight, bornWeight, Fin.sum_univ_two]

theorem ch6_binary_scale : 2 * ch6ClockScale (Fin 2)^2 = 1 := by
  rw [ch6_clockScale_sq (Fin 2)]
  norm_num

theorem ch6_binary_clock_complete : Ch6ClockResolution (ch6BinaryKet (ch6ClockScale (Fin 2))) :=
  ch6_binary_resolution _ (ch6_clockScale_pos (Fin 2)).le ch6_binary_scale

/-- 位相 π は符号反転に対応する。 -/
theorem ch6_phase_pi : phase Real.pi = -1 := by
  unfold phase
  rw [mul_comm Complex.I]
  exact Complex.exp_pi_mul_I

/-- 時計の二つのスペクトルを 0,ℏ とする例。対象は Q-k を採る。 -/
def ch6BinarySpectrum (b : ModelParameters) : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else b.hbar

theorem ch6_binary_read_zero (b : ModelParameters) (r : ℝ) :
    ch6ClockKet b (ch6BinarySpectrum b) r 0 = ch6BinaryKet r 0 := by
  funext i
  fin_cases i <;> norm_num [ch6ClockKet, ch6BinaryKet, phase]

theorem ch6_binary_read_pi (b : ModelParameters) (r : ℝ) :
    ch6ClockKet b (ch6BinarySpectrum b) r Real.pi = ch6BinaryKet r 1 := by
  funext i
  fin_cases i
  · norm_num [ch6ClockKet, ch6BinarySpectrum, ch6BinaryKet, phase]
  · have hh : b.hbar ≠ 0 := ne_of_gt b.hbar_pos
    have he : b.hbar*Real.pi/b.hbar = Real.pi := by field_simp [hh] <;> ring
    norm_num [ch6ClockKet, ch6BinarySpectrum, ch6BinaryKet, he, ch6_phase_pi]

/-- 二結果 0,π の読出しは完全な有限測定の例になる。連続時計ではない。 -/
def ch6BinaryReadFamily (b : ModelParameters) (a : Fin 2) : TemporalAmplitude (Fin 2) :=
  ch6ClockKet b (ch6BinarySpectrum b) (ch6ClockScale (Fin 2)) (if a = 0 then 0 else Real.pi)

theorem ch6_binary_read_family_complete (b : ModelParameters) :
    Ch6ClockResolution (ch6BinaryReadFamily b) := by
  have he : ch6BinaryReadFamily b = ch6BinaryKet (ch6ClockScale (Fin 2)) := by
    funext a
    fin_cases a
    · simpa [ch6BinaryReadFamily] using ch6_binary_read_zero b (ch6ClockScale (Fin 2))
    · simpa [ch6BinaryReadFamily] using ch6_binary_read_pi b (ch6ClockScale (Fin 2))
  rw [he]
  exact ch6_binary_clock_complete

/-! ## 6.6　周期時計と時計方向の限界 -/

/-- 周期的な時計ketから直接取り出した実数読みは大域的に狭義単調になれない。
    周期の回数を記録する別自由度はこの仮定の範囲外。 -/
theorem ch6_periodic_read_no_global_order {I : Type} (c : ℝ → TemporalAmplitude I)
    (read : TemporalAmplitude I → ℝ) (L : ℝ) (hL : 0 < L)
    (hp : ∀ t, c (t+L) = c t) : ¬ StrictMono (fun t => read (c t)) := by
  apply ch3_periodic_clock_not_strictMono _ L hL
  intro t
  change read (c (t+L)) = read (c t)
  rw [hp]

/-- 各モードが共通周期を持つなら時計ketも周期的。 -/
theorem ch6_clockKet_periodic {I : Type} (b : ModelParameters) (k : I → ℝ) (r L : ℝ)
    (hp : ∀ i, phase (k i*L/b.hbar) = 1) (t : ℝ) :
    ch6ClockKet b k r (t+L) = ch6ClockKet b k r t := by
  funext i
  unfold ch6ClockKet
  rw [show k i*(t+L)/b.hbar = k i*t/b.hbar + k i*L/b.hbar by ring,
    phase_add, hp i, mul_one]

/-- 読みが零だけ増える変位でも、一般には時間的位相は零とは限らない。 -/
theorem ch6_internal_phase_difference (b : ModelParameters) (e k s : ℝ) :
    temporalPhase b (ch5CommonBranchEnergy e k) (s • axis 1) -
      temporalPhase b (ch5CommonBranchEnergy e (-k)) (s • axis 1) = -2*k*s/b.hbar := by
  unfold temporalPhase
  rw [dot3_smul_right, dot3_smul_right, ch4_dot_axis, ch4_dot_axis]
  norm_num [ch5CommonBranchEnergy, vec3] <;> ring

/-- 時計方向を axis 0 に選んだ場合、第五章の二モードの射影エネルギーは等しい。
    横方向の共役量はこれと独立に異なり得る。 -/
theorem ch6_common_projection (e k : ℝ) :
    energyProjection (axis 0) (ch5CommonBranchEnergy e k) = e ∧
    energyProjection (axis 0) (ch5CommonBranchEnergy e (-k)) = e := by
  constructor <;> norm_num [energyProjection, axis, ch5CommonBranchEnergy, vec3, dot3]

theorem ch6_common_magnitude_sq (e k : ℝ) :
    energyMagnitude (ch5CommonBranchEnergy e k)^2 = e^2+k^2 := by
  rw [energyMagnitude_sq]
  norm_num [normSquared, ch5CommonBranchEnergy, vec3, dot3] <;> ring

theorem ch6_magnitude_not_projection (e k : ℝ) (hk : k ≠ 0) :
    energyMagnitude (ch5CommonBranchEnergy e k) ≠
      energyProjection (axis 0) (ch5CommonBranchEnergy e k) := by
  intro h
  rw [(ch6_common_projection e k).1] at h
  have hs := ch6_common_magnitude_sq e k
  rw [h] at hs
  have hp : 0 < k^2 := sq_pos_of_ne_zero hk
  linarith

/-- 横方向の変位で、二つの時間モードに相対符号が生じる具体例。
    時計候補の読みは同じ。空間並進との物理的対応はまだ導いていない。 -/
theorem ch6_fixed_clock_nontrivial_phase (b : ModelParameters) (T : Vec3)
    (e k : ℝ) (hk : k ≠ 0) :
    ∃ d : Vec3, clockProjection (axis 0) (T+d) = clockProjection (axis 0) T ∧
      phase (temporalPhase b (ch5CommonBranchEnergy e k) d -
        temporalPhase b (ch5CommonBranchEnergy e (-k)) d) = -1 := by
  let s : ℝ := -(Real.pi*b.hbar)/(2*k)
  refine ⟨s • axis 1, ch6_clock_fixed_axis T s, ?_⟩
  rw [ch6_internal_phase_difference]
  have hh : b.hbar ≠ 0 := ne_of_gt b.hbar_pos
  have he : -2*k*s/b.hbar = Real.pi := by
    dsimp [s]
    field_simp [hk, hh] <;> ring
  rw [he, ch6_phase_pi]

/-! ## 6.7　第五章の交換チャネルとの接続
時計側の添字は対象側の添字に対応するよう付け替える。
成分 a を実際の観測エネルギーとすることは別条件。
第五章の同じ候補相互作用を用いて、質量殻と固定全共役量に整合する状態を得る。 -/

def ch6PairSystem (E F : EnergyVector) (a : TemporalIndex) : Fin 2 → ℝ :=
  fun i => ch5ChargeA E F i a

def ch6PairClock (E F : EnergyVector) (a : TemporalIndex) : Fin 2 → ℝ :=
  fun i => ch5ChargeB E F i a

theorem ch6_pair_complement (E F : EnergyVector) (a : TemporalIndex) :
    Ch6Complementary (ch6PairSystem E F a) (ch6PairClock E F a) ((E+F) a) := by
  intro i
  have h := congrFun (ch5_total_charge_constant E F i) a
  exact h

theorem ch6_pair_history_kernel (E F : EnergyVector) (a : TemporalIndex) :
    ch5DiagonalAction
      (ch6TotalConstraint (ch6PairSystem E F a) (ch6PairClock E F a) ((E+F) a))
      (ch6JointAmplitude ch5Output) = 0 :=
  ch6_history_kernel _ _ _ (ch6_pair_complement E F a) ch5Output

theorem ch6_pair_history_weight : ch6JointWeight (ch6History ch5Output) = 1 :=
  (ch6_history_weight ch5Output).trans ch5_output_weight

/-- 第五章の積状態表示との時計ラベル付け替え。 -/
theorem ch6_pair_history_relabel (u : TemporalAmplitude (Fin 2)) (i j : Fin 2) :
    ch6History u j i = ch5Embed u i (if j = 0 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [ch6History, ch5Embed]

/-- 二つの成分の差が零でないなら生成子は定数倍恒等ではない。 -/
theorem ch6_pair_system_distinct (E F : EnergyVector) (a : TemporalIndex) (h : E a ≠ F a) :
    ch6PairSystem E F a 0 ≠ ch6PairSystem E F a 1 := by
  simpa [ch6PairSystem, ch5ChargeA] using h

/-- 第五章の非積状態における条件付き密度行列の非自明な変化。
    E_a≠F_a の成分を生成子候補に選ぶ場合に限る。 -/
theorem ch6_pair_conditional_nontrivial (b : ModelParameters) (E F : EnergyVector)
    (a : TemporalIndex) (hd : E a ≠ F a) :
    ∃ τ : ℝ, ch2Outer (ch6Conditional b (ch6PairClock E F a) τ ch5Output) ≠
      ch2Outer ch5Output := by
  let τ : ℝ := Real.pi*b.hbar/(F a-E a)
  refine ⟨τ, ?_⟩
  intro h
  rw [ch6_conditional_density b _ _ ((E+F) a) τ (ch6_pair_complement E F a) ch5Output] at h
  have he := congrArg (fun A : Ch2Matrix (Fin 2) => A 0 1) h
  change ch2Outer (ch6SystemAmplitude b (ch6PairSystem E F a) τ ch5Output) 0 1 =
    ch2Outer ch5Output 0 1 at he
  rw [ch6_system_outer_entry] at he
  have h0 : ch6PairSystem E F a 0 = E a := by norm_num [ch6PairSystem, ch5ChargeA]
  have h1 : ch6PairSystem E F a 1 = F a := by norm_num [ch6PairSystem, ch5ChargeA]
  have hh : b.hbar ≠ 0 := ne_of_gt b.hbar_pos
  have hg : F a-E a ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  have hphase : (F a-E a)*τ/b.hbar = Real.pi := by
    dsimp [τ]
    field_simp [hg, hh] <;> ring
  rw [h0, h1, hphase, ch6_phase_pi] at he
  norm_num [ch2Outer, ch5_output_zero, ch5_output_one] at he

/-! ## 6.8　物理的同定の未決仕様と統合定理
以下の Goal は入力公理ではない。実際の時計操作・読み・生成子・記録との
対応は後続章で検証する。 -/

/-- 実際のエネルギー読みが選んだ射影と一致するかの判定。 -/
def Ch6EnergyIdentification (n : Vec3) (actual : EnergyCandidate) : Prop :=
  ∀ z : PhasePoint, actual z = energyProjection n (temporalEnergy z)

/-- 時計候補の較正と物理的な読みの一致。物理的経路は別途構成する。 -/
def Ch6ClockIdentification (n : Vec3) (actual : ClockCandidate) : Prop :=
  ∀ z : PhasePoint, actual z = clockProjection n z.1.2

/-- 記録・操作の物理的順序と時計読みが厳密に整合するかの仕様。 -/
def Ch6OrderGoal {S : Type} (before : S → S → Prop) (read : S → ℝ) : Prop :=
  (∃ s t, before s t) ∧ ∀ s t, before s t → read s < read t

/-- 同一の有限交換チャネルで、質量殻・全保存量固定・条件付き発展をまとめる。
    この定理は古典時計の物理的実現・空間波動性・熱力学的時間の矢を含まない。 -/
theorem ch06_clock_certificate (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (a : TemporalIndex) :
    (∀ i, Ch5PairAllowed b p E F i) ∧
    ch6JointWeight (ch6History ch5Output) = 1 ∧
    ch5DiagonalAction
      (ch6TotalConstraint (ch6PairSystem E F a) (ch6PairClock E F a) ((E+F) a))
      (ch6JointAmplitude ch5Output) = 0 ∧
    (∀ τ : ℝ, IsNormalized (ch6Conditional b (ch6PairClock E F a) τ ch5Output)) ∧
    (∀ τ : ℝ, ch2Outer (ch6Conditional b (ch6PairClock E F a) τ ch5Output) =
      ch2Outer (ch6SystemAmplitude b (ch6PairSystem E F a) τ ch5Output)) ∧
    (∀ (i : Fin 2) (τ : ℝ), Complex.I * (b.hbar : ℂ) *
      deriv (fun t : ℝ => ch6SystemAmplitude b (ch6PairSystem E F a) t ch5Output i) τ =
      ch5DiagonalAction (ch6PairSystem E F a)
        (ch6SystemAmplitude b (ch6PairSystem E F a) τ ch5Output) i) := by
  refine ⟨ch5_pair_allowed b p E F hE hF, ch6_pair_history_weight,
    ch6_pair_history_kernel E F a, ?_, ?_, ?_⟩
  · intro τ
    exact ch6_conditional_normalized b (ch6PairClock E F a) τ ch5Output ch5_output_weight
  · intro τ
    exact ch6_conditional_density b _ _ ((E+F) a) τ (ch6_pair_complement E F a) ch5Output
  · intro i τ
    exact ch6_system_schrodinger b _ ch5Output i τ

/-! ## 6.9　公理依存監査
以下は実行時の監査命令であり、実行結果ではない。
追加の物理的構成条件は定義・引数にも現れる。 -/

#print axioms ch6_clock_calibration
#print axioms ch6_clock_path_strictMono
#print axioms ch6_transverse_keeps_clock
#print axioms ch6_projection_generator
#print axioms ch6_history_weight
#print axioms ch6_history_kernel_iff
#print axioms ch6_history_kernel
#print axioms ch6_history_global_phase
#print axioms ch6_contract_matched
#print axioms ch6_read_weight
#print axioms ch6_normalized_clockKet
#print axioms ch6_clock_outcome_probability
#print axioms ch6_conditional_normalized
#print axioms ch6_conditional_renormalize
#print axioms ch6_read_complement
#print axioms ch6_system_weight
#print axioms ch6_conditional_density
#print axioms ch6_system_deriv
#print axioms ch6_system_schrodinger
#print axioms ch6_system_outer_entry
#print axioms ch6_resolution_probability
#print axioms ch6_binary_read_family_complete
#print axioms ch6_periodic_read_no_global_order
#print axioms ch6_clockKet_periodic
#print axioms ch6_magnitude_not_projection
#print axioms ch6_fixed_clock_nontrivial_phase
#print axioms ch6_pair_complement
#print axioms ch6_pair_history_kernel
#print axioms ch6_pair_history_relabel
#print axioms ch6_pair_conditional_nontrivial
#print axioms ch06_clock_certificate

end TemporalReconstruction
