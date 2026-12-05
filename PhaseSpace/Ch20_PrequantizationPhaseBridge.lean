module

public import PhaseSpace.Ch17_TemporalMinimality

/-!
# 第七部　正準構造と量子位相の幾何学的橋渡し
# 第二十章　プレ量子化接続と時間的・空間的位相の幾何学的対応

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
既存の第一〜十七章を変更せず継承する。第十九章には依存しない。

P1. 平坦な PhasePoint 上の自明束の局所角度表示 (z,φ) を採用する。
    α = dφ − θ/ℏ。曲率は定数接ベクトルに関する方向微分で検査する。
    位相は既存の phase を用いる。U(1) 主束一般のライブラリ形式化ではない。
P2. 直線・区分直線の平行輸送は θ の線積分の多項式原始関数で構成する。
    開経路の位相は局所自明化に依存する。閉経路の位相を区別する。
P3. 相対接続は空間側と時間側の接続の差。相対角を固定する条件は
    別個の構成条件であり、元の接続の水平性だけからは従わない。
P4. 固定線形時計の下で横方向のユークリッド二乗ノルムを最小化する。
    最小化原理自体を質量殻から導出したとは主張しない。
P5. 自由制約の Hamiltonian ベクトル場との整合性と反例を調べる。
    モード依存 lift の正準性は自動ではない。固定共通 lift の障害も残る。

証明範囲：局所曲率、直線の水平角度、矩形ホロノミー、端点ゲージ変換、
位相輸送の一致・非一意性、最小二乗ノルムの一意解、位相周期、
自由制約流と位相対応の不一致、正準性の反例、共通 lift の次元障害。
量子化の偏極、物理 Hilbert 空間との対応、一般多様体上のプレ量子化、
物理時計・実空間干渉・相互作用による lift の選択は未決である。

実行：lake build +PhaseSpace.Ch20_PrequantizationPhaseBridge
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 20.1　正準一形式・局所接続と曲率 -/

abbrev Ch20Bundle := PhasePoint × ℝ

/-- 局所角度座標の接ベクトル (v,a) に対する接続。 -/
def ch20Connection (b : ModelParameters) (z v : PhasePoint) (a : ℝ) : ℝ :=
  a - canonicalOneForm z v / b.hbar

theorem ch20_theta_add_base (z u v : PhasePoint) :
    canonicalOneForm (z+u) v = canonicalOneForm z v + canonicalOneForm u v := by
  change dot3 (z.2.1+u.2.1) v.1.1 + dot3 (z.2.2+u.2.2) v.1.2 = _
  simp only [dot3_add_left, canonicalOneForm]
  ring

theorem ch20_theta_smul_base (s : ℝ) (u v : PhasePoint) :
    canonicalOneForm (s • u) v = s * canonicalOneForm u v := by
  change dot3 (s • u.2.1) v.1.1 + dot3 (s • u.2.2) v.1.2 = _
  simp only [dot3_smul_left, canonicalOneForm]
  ring

theorem ch20_theta_add_tangent (z u v : PhasePoint) :
    canonicalOneForm z (u+v) = canonicalOneForm z u + canonicalOneForm z v := by
  change dot3 z.2.1 (u.1.1+v.1.1) + dot3 z.2.2 (u.1.2+v.1.2) = _
  simp only [dot3_add_right, canonicalOneForm]
  ring

theorem ch20_theta_smul_tangent (s : ℝ) (z v : PhasePoint) :
    canonicalOneForm z (s • v) = s * canonicalOneForm z v := by
  change dot3 z.2.1 (s • v.1.1) + dot3 z.2.2 (s • v.1.2) = _
  simp only [dot3_smul_right, canonicalOneForm]
  ring

theorem ch20_theta_neg_base (z v : PhasePoint) :
    canonicalOneForm (-z) v = -canonicalOneForm z v := by
  simpa using ch20_theta_smul_base (-1 : ℝ) z v

theorem ch20_theta_neg_tangent (z v : PhasePoint) :
    canonicalOneForm z (-v) = -canonicalOneForm z v := by
  simpa using ch20_theta_smul_tangent (-1 : ℝ) z v

theorem ch20_theta_affine (z u v : PhasePoint) (t : ℝ) :
    canonicalOneForm (z+t • u) v = canonicalOneForm z v + t*canonicalOneForm u v := by
  rw [ch20_theta_add_base, ch20_theta_smul_base]

theorem ch20_theta_directional_deriv (z u v : PhasePoint) (t : ℝ) :
    HasDerivAt (fun s : ℝ => canonicalOneForm (z+s • u) v)
      (canonicalOneForm u v) t := by
  have he : (fun s : ℝ => canonicalOneForm (z+s • u) v) =
      fun s => canonicalOneForm z v + s*canonicalOneForm u v := by
    funext s
    exact ch20_theta_affine z u v s
  rw [he]
  simpa using ((hasDerivAt_id t).mul_const (canonicalOneForm u v)).const_add
    (canonicalOneForm z v)

/-- 定数接ベクトルの Lie 括弧は零。dθ(u,v)=D_u θ(v)−D_v θ(u)。 -/
theorem ch20_dtheta (u v : PhasePoint) :
    canonicalOneForm u v - canonicalOneForm v u =
      -canonicalTwoForm u v := by
  unfold canonicalOneForm canonicalTwoForm dot3
  ring

theorem ch20_connection_vertical (b : ModelParameters) (z : PhasePoint) (a : ℝ) :
    ch20Connection b z 0 a = a := by
  simp [ch20Connection, canonicalOneForm]

theorem ch20_connection_directional_deriv
    (b : ModelParameters) (z u v : PhasePoint)
    (a t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ch20Connection b (z+s • u) v a)
      (-canonicalOneForm u v/b.hbar) t := by
  have he :
      (fun s : ℝ => ch20Connection b (z+s • u) v a) =
      (fun s : ℝ =>
        (a - canonicalOneForm z v / b.hbar) +
        s * (-canonicalOneForm u v / b.hbar)) := by
    funext s
    unfold ch20Connection
    rw [ch20_theta_affine]
    ring
  rw [he]
  simpa using
    ((hasDerivAt_id t).mul_const
      (-canonicalOneForm u v / b.hbar)).const_add
      (a - canonicalOneForm z v / b.hbar)

/-- 実際の方向微分の反対称化として局所曲率を定義する。 -/
def ch20Curvature (b : ModelParameters) (z u v : PhasePoint) : ℝ :=
  deriv (fun t : ℝ => ch20Connection b (z+t • u) v 0) 0 -
  deriv (fun t : ℝ => ch20Connection b (z+t • v) u 0) 0

theorem ch20_curvature (b : ModelParameters) (z u v : PhasePoint) :
    ch20Curvature b z u v = canonicalTwoForm u v / b.hbar := by
  unfold ch20Curvature
  rw [(ch20_connection_directional_deriv b z u v 0 0).deriv,
    (ch20_connection_directional_deriv b z v u 0 0).deriv, ← sub_div]
  have h := ch20_dtheta u v
  have he : -canonicalOneForm u v - -canonicalOneForm v u = canonicalTwoForm u v := by
    linarith
  rw [he]

/-! ## 20.2　水平角度と直線の平行輸送 -/

def Ch20Horizontal (b : ModelParameters) (z v : PhasePoint) (a : ℝ) : Prop :=
  ch20Connection b z v a = 0

theorem ch20_horizontal_iff (b : ModelParameters) (z v : PhasePoint) (a : ℝ) :
    Ch20Horizontal b z v a ↔ a = canonicalOneForm z v / b.hbar := by
  unfold Ch20Horizontal ch20Connection
  exact sub_eq_zero

/-- 水平性が一意に決めるのは、指定された基底接ベクトルの角度速度である。 -/
theorem ch20_horizontal_existsUnique (b : ModelParameters) (z v : PhasePoint) :
    ∃! a : ℝ, Ch20Horizontal b z v a := by
  refine ⟨canonicalOneForm z v/b.hbar, (ch20_horizontal_iff b z v _).mpr rfl, ?_⟩
  intro a ha
  exact (ch20_horizontal_iff b z v a).mp ha

/-- 線 z+t v に沿う θ の原始関数（初期作用零）。 -/
def ch20LineAction (z v : PhasePoint) (t : ℝ) : ℝ :=
  t * canonicalOneForm z v + t^2 * canonicalOneForm v v / 2

theorem ch20_lineAction_zero (z v : PhasePoint) : ch20LineAction z v 0 = 0 := by
  simp [ch20LineAction]

theorem ch20_lineAction_deriv (z v : PhasePoint) (t : ℝ) :
    HasDerivAt (ch20LineAction z v) (canonicalOneForm (z+t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ => s*canonicalOneForm z v)
      (canonicalOneForm z v) t := by
    simpa using (hasDerivAt_id t).mul_const (canonicalOneForm z v)
  have h2 : HasDerivAt (fun s : ℝ => s^2*canonicalOneForm v v/2)
      (t*canonicalOneForm v v) t := by
    have h := (((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const
      (canonicalOneForm v v)).div_const 2
    convert h using 1 <;> simp [pow_two] <;> ring
  rw [ch20_theta_affine]
  exact h1.add h2

def ch20LineAngle (b : ModelParameters) (z v : PhasePoint) (φ t : ℝ) : ℝ :=
  φ + ch20LineAction z v t / b.hbar

theorem ch20_lineAngle_initial (b : ModelParameters) (z v : PhasePoint) (φ : ℝ) :
    ch20LineAngle b z v φ 0 = φ := by
  simp [ch20LineAngle, ch20_lineAction_zero]

theorem ch20_lineAngle_deriv (b : ModelParameters) (z v : PhasePoint) (φ t : ℝ) :
    HasDerivAt (ch20LineAngle b z v φ)
      (canonicalOneForm (z+t • v) v/b.hbar) t := by
  unfold ch20LineAngle
  exact ((ch20_lineAction_deriv z v t).div_const b.hbar).const_add φ

theorem ch20_line_horizontal (b : ModelParameters) (z v : PhasePoint) (φ t : ℝ) :
    Ch20Horizontal b (z+t • v) v (deriv (ch20LineAngle b z v φ) t) := by
  rw [(ch20_lineAngle_deriv b z v φ t).deriv]
  exact (ch20_horizontal_iff b _ _ _).mpr rfl

/-- 区分直線の各辺の作用。上の原始関数の端点差。 -/
def ch20EdgeAction (z v : PhasePoint) : ℝ :=
  canonicalOneForm z v + canonicalOneForm v v / 2

theorem ch20_edge_endpoint (z v : PhasePoint) :
    ch20LineAction z v 1 - ch20LineAction z v 0 = ch20EdgeAction z v := by
  simp [ch20LineAction, ch20EdgeAction]

def ch20Transport (b : ModelParameters) (z v : PhasePoint) : ℂ :=
  phase (ch20EdgeAction z v / b.hbar)

theorem ch20_transport_unit (b : ModelParameters) (z v : PhasePoint) :
    ‖ch20Transport b z v‖ = 1 := phase_norm _

def ch20SpatialTangent (dx : Vec3) : PhasePoint := ((dx,0),(0,0))
def ch20TemporalTangent (dT : Vec3) : PhasePoint := ((0,dT),(0,0))
def ch20JointTangent (dx dT : Vec3) : PhasePoint := ((dx,dT),(0,0))

theorem ch20_spatial_transport (b : ModelParameters) (z : PhasePoint) (dx : Vec3) :
    ch20Transport b z (ch20SpatialTangent dx) = ch7SpatialCharacter b z.2.1 dx := by
  simp [ch20Transport, ch20EdgeAction, ch20SpatialTangent, canonicalOneForm,
    ch7SpatialCharacter, ch7SpatialPhase]

theorem ch20_temporal_transport (b : ModelParameters) (z : PhasePoint) (dT : Vec3) :
    ch20Transport b z (ch20TemporalTangent dT) = temporalCharacter b (temporalEnergy z) dT := by
  unfold ch20Transport ch20EdgeAction temporalCharacter temporalPhase
  rw [canonicalOneForm_energy_sign z]
  simp [ch20TemporalTangent, canonicalOneForm]

theorem ch20_joint_transport (b : ModelParameters) (z : PhasePoint) (dx dT : Vec3) :
    ch20Transport b z (ch20JointTangent dx dT) =
      phase ((dot3 z.2.1 dx-dot3 (temporalEnergy z) dT)/b.hbar) := by
  unfold ch20Transport ch20EdgeAction
  rw [canonicalOneForm_energy_sign z]
  simp [ch20JointTangent, canonicalOneForm]

/-- 任意の時間側変位に水平角度速度が存在。水平性のみでは dT を選ばない。 -/
theorem ch20_horizontal_any_temporal (b : ModelParameters) (z : PhasePoint) (dx dT : Vec3) :
    ∃! a : ℝ, Ch20Horizontal b z (ch20JointTangent dx dT) a :=
  ch20_horizontal_existsUnique b z _

/-! ## 20.3　閉経路・ホロノミー・ゲージ -/

/-- 矩形 z→z+u→z+u+v→z+v→z の線積分。 -/
def ch20RectangleAction (z u v : PhasePoint) : ℝ :=
  ch20EdgeAction z u + ch20EdgeAction (z+u) v +
  ch20EdgeAction (z+u+v) (-u) + ch20EdgeAction (z+v) (-v)

theorem ch20_rectangle_action (z u v : PhasePoint) :
    ch20RectangleAction z u v = -canonicalTwoForm u v := by
  unfold ch20RectangleAction ch20EdgeAction
  simp only [ch20_theta_add_base, ch20_theta_neg_base, ch20_theta_neg_tangent]
  have h := ch20_dtheta u v
  linarith

def ch20RectangleHolonomy (b : ModelParameters) (z u v : PhasePoint) : ℂ :=
  phase (ch20RectangleAction z u v / b.hbar)

theorem ch20_rectangle_holonomy (b : ModelParameters) (z u v : PhasePoint) :
    ch20RectangleHolonomy b z u v = phase (-canonicalTwoForm u v/b.hbar) := by
  rw [ch20RectangleHolonomy, ch20_rectangle_action]

/-- 水平輸送の向きに従い exp(−i∫曲率) になる。 -/
theorem ch20_rectangle_curvature (b : ModelParameters) (z u v : PhasePoint) :
    ch20RectangleHolonomy b z u v = phase (-ch20Curvature b z u v) := by
  rw [ch20_rectangle_holonomy, ch20_curvature, neg_div]

theorem ch20_fixed_momenta_rectangle (b : ModelParameters) (z : PhasePoint)
    (dx dT dy dS : Vec3) :
    ch20RectangleHolonomy b z (ch20JointTangent dx dT) (ch20JointTangent dy dS) = 1 := by
  rw [ch20_rectangle_holonomy]
  simp [ch20JointTangent, canonicalTwoForm, phase]

/-- 非自明な閉経路位相の例。全相空間上の矩形であり質量殻上の経路とは限らない。 -/
theorem ch20_nontrivial_rectangle (b : ModelParameters) (z : PhasePoint) :
    ch20RectangleHolonomy b z (xCoeff 0) ((Real.pi*b.hbar) • pCoeff 0) = -1 := by
  rw [ch20_rectangle_holonomy, canonicalTwoForm_smul_right]
  have he : canonicalTwoForm (xCoeff 0) (pCoeff 0) = 1 := by
    simp [canonicalTwoForm, xCoeff, pCoeff, dot3_axis]
  rw [he, mul_one]
  have harg : -(Real.pi*b.hbar)/b.hbar = -Real.pi := by
    field_simp [ne_of_gt b.hbar_pos] <;> ring
  rw [harg, ← ch6_star_phase, ch6_phase_pi] <;> simp

/-- 開経路の角度を g(z+v)−g(z) だけ変える局所ゲージ表示。 -/
def ch20GaugeAngle (b : ModelParameters) (g : PhasePoint → ℝ) (z v : PhasePoint) : ℝ :=
  ch20EdgeAction z v / b.hbar + g (z+v) - g z

theorem ch20_gauge_rectangle (b : ModelParameters) (g : PhasePoint → ℝ) (z u v : PhasePoint) :
    ch20GaugeAngle b g z u + ch20GaugeAngle b g (z+u) v +
      ch20GaugeAngle b g (z+u+v) (-u) + ch20GaugeAngle b g (z+v) (-v) =
        ch20RectangleAction z u v / b.hbar := by
  have h1 : z+u+v+(-u) = z+v := by abel
  have h2 : z+v+(-v) = z := by abel
  unfold ch20GaugeAngle ch20RectangleAction
  rw [h1,h2]
  ring

/-- 同じ局所表示における位相差の輸送。閉経路のホロノミーとは別。 -/
theorem ch20_gauge_transport (b : ModelParameters) (g : PhasePoint → ℝ) (z v : PhasePoint) :
    phase (ch20GaugeAngle b g z v) =
      ch20Transport b z v * phase (g (z+v)-g z) := by
  unfold ch20GaugeAngle ch20Transport
  rw [show ch20EdgeAction z v / b.hbar + g (z+v) - g z =
    ch20EdgeAction z v / b.hbar + (g (z+v)-g z) by ring, phase_add]

/-- 固定運動量葉では θ は完全微分になる。局所ゲージによって座標方向の
    開経路位相を消せる。物理的な相対位相には経路・端点の同定が必要。 -/
theorem ch20_fixed_momenta_open_gauge (b : ModelParameters) (z : PhasePoint)
    (dx dT : Vec3) :
    ch20GaugeAngle b (fun w => -canonicalOneForm z w/b.hbar) z
      (ch20JointTangent dx dT) = 0 := by
  unfold ch20GaugeAngle ch20EdgeAction
  dsimp only
  rw [ch20_theta_add_tangent]
  have hz : canonicalOneForm (ch20JointTangent dx dT) (ch20JointTangent dx dT) = 0 := by
    simp [ch20JointTangent, canonicalOneForm]
  rw [hz]
  ring

/-! ## 20.4　相対接続・固定時計・最小ノルム lift -/

/-- α_rel=dφ_rel−(θ_x−θ_T)/ℏ。θ_T=−E·dT。
    元の α とは異なる。比較するファイバーの同定は局所表示の入力。 -/
def ch20RelativeConnection (b : ModelParameters) (p E dx dT : Vec3) (a : ℝ) : ℝ :=
  a - (dot3 p dx + dot3 E dT)/b.hbar

theorem ch20_relative_horizontal_iff (b : ModelParameters) (p E dx dT : Vec3) :
    ch20RelativeConnection b p E dx dT 0 = 0 ↔ -dot3 E dT = dot3 p dx := by
  unfold ch20RelativeConnection
  constructor
  · intro h
    have hz : (dot3 p dx+dot3 E dT)/b.hbar = 0 := by linarith
    have hn := (div_eq_iff (ne_of_gt b.hbar_pos)).mp hz
    linarith
  · intro h
    rw [show dot3 p dx+dot3 E dT = 0 by linarith]
    simp

/-- 相対角固定と実数位相対応は同値。新しい力学的導出ではない。 -/
theorem ch20_relative_transfer_iff (b : ModelParameters) (p E : Vec3) (F : Vec3 → Vec3) :
    (∀ dx, ch20RelativeConnection b p E dx (F dx) 0 = 0) ↔ PhaseTransferGoal p E F := by
  constructor
  · intro h dx
    exact (ch20_relative_horizontal_iff b p E dx (F dx)).mp (h dx)
  · intro h dx
    exact (ch20_relative_horizontal_iff b p E dx (F dx)).mpr (h dx)

/-- 複素位相の比（局所表示での比較）。 -/
theorem ch20_relative_phase_ratio (b : ModelParameters) (p E dx dT : Vec3) :
    ch7SpatialCharacter b p dx * star (temporalCharacter b E dT) =
      phase ((dot3 p dx + dot3 E dT)/b.hbar) := by
  unfold ch7SpatialCharacter ch7SpatialPhase temporalCharacter temporalPhase
  rw [ch6_star_phase, ← phase_add]
  congr 1
  ring

/-- 比が1でも、一般には実数位相差零でなく 2π の整数倍である。 -/
theorem ch20_relative_phase_period (b : ModelParameters) (p E dx dT : Vec3) :
    ch7SpatialCharacter b p dx * star (temporalCharacter b E dT) = 1 ↔
      ∃ k : ℤ, dot3 p dx + dot3 E dT = 2*Real.pi*b.hbar*(k : ℝ) := by
  rw [ch20_relative_phase_ratio, ch4_phase_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have he := (div_eq_iff (ne_of_gt b.hbar_pos)).mp hk
    linear_combination he
  · rintro ⟨k,hk⟩
    refine ⟨k, (div_eq_iff (ne_of_gt b.hbar_pos)).mpr ?_⟩
    linear_combination hk

/-- 固定時計における許容変位。 -/
def Ch20Feasible (n p E dx dT : Vec3) : Prop :=
  dot3 n dT = 0 ∧ -dot3 E dT = dot3 p dx

theorem ch20_feasible_exists (n p E dx : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0) :
    Ch20Feasible n p E dx (ch7TransverseLift n p E dx) :=
  ⟨ch7_transverse_lift_clock n p E hn dx, ch7_transverse_lift_transfer n p E hn hE dx⟩

/-- 横方向エネルギーが零なら、非零の p·dx は移せない。 -/
theorem ch20_zero_transverse_feasible_iff (n p E dx : Vec3)
    (hE : ch6TransversePart n E = 0) :
    (∃ dT : Vec3, Ch20Feasible n p E dx dT) ↔ dot3 p dx = 0 := by
  constructor
  · rintro ⟨dT,hc,ht⟩
    have he := ch6_transverse_decomposition n E
    rw [hE, add_zero] at he
    have hz : dot3 E dT = 0 := by rw [he, dot3_smul_left, hc, mul_zero]
    linarith
  · intro h
    exact ⟨0, by simp, by simp [h]⟩

/-- 最小解と任意の許容解の差は最小解に直交する。 -/
theorem ch20_lift_residual_orthogonal (n p E dx dT : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0)
    (h : Ch20Feasible n p E dx dT) :
    dot3 (ch7TransverseLift n p E dx) (dT-ch7TransverseLift n p E dx) = 0 := by
  let L := ch7TransverseLift n p E dx
  have hf := ch20_feasible_exists n p E dx hn hE
  have hn0 : dot3 n (dT-L) = 0 := by
    rw [ch6_dot_sub_right, h.1]
    change 0 - dot3 n (ch7TransverseLift n p E dx) = 0
    rw [hf.1, sub_self]
  have hE0 : dot3 E (dT-L) = 0 := by
    rw [ch6_dot_sub_right]
    change dot3 E dT-dot3 E (ch7TransverseLift n p E dx) = 0
    linarith [h.2, hf.2]
  have ht : dot3 (ch6TransversePart n E) (dT-L) = 0 := by
    unfold ch6TransversePart
    rw [ch7_dot_sub_left, dot3_smul_left, hn0, hE0]
    ring
  change dot3 ((-dot3 p dx/normSquared (ch6TransversePart n E)) •
    ch6TransversePart n E) (dT-L) = 0
  rw [dot3_smul_left, ht, mul_zero]

theorem ch20_norm_residual (a v : Vec3) (h : dot3 a (v-a) = 0) :
    normSquared v = normSquared a + normSquared (v-a) := by
  have he : a+(v-a) = v := by abel
  calc
    normSquared v = normSquared (a+(v-a)) := by rw [he]
    _ = normSquared a + normSquared (v-a) := by
      unfold normSquared
      rw [dot3_add_left, dot3_add_right, dot3_add_right, h, dot3_comm (v-a) a, h]
      ring

/-- ピタゴラス型恒等式。ユークリッド計量を選んだ場合の厳密な最小化。 -/
theorem ch20_lift_pythagoras (n p E dx dT : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0) (h : Ch20Feasible n p E dx dT) :
    normSquared dT = normSquared (ch7TransverseLift n p E dx) +
      normSquared (dT-ch7TransverseLift n p E dx) :=
  ch20_norm_residual _ _ (ch20_lift_residual_orthogonal n p E dx dT hn hE h)

theorem ch20_lift_minimal (n p E dx dT : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0) (h : Ch20Feasible n p E dx dT) :
    normSquared (ch7TransverseLift n p E dx) ≤ normSquared dT := by
  linarith [ch20_lift_pythagoras n p E dx dT hn hE h,
    normSquared_nonneg (dT-ch7TransverseLift n p E dx)]

theorem ch20_lift_equal_iff (n p E dx dT : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0) (h : Ch20Feasible n p E dx dT) :
    normSquared dT = normSquared (ch7TransverseLift n p E dx) ↔
      dT = ch7TransverseLift n p E dx := by
  constructor
  · intro he
    have hz : normSquared (dT-ch7TransverseLift n p E dx) = 0 := by
      linarith [ch20_lift_pythagoras n p E dx dT hn hE h]
    exact sub_eq_zero.mp (dot3_self_eq_zero _ hz)
  · intro he
    rw [he]

/-- 既存の式(4.4)は最小化を追加したときの一意解。 -/
theorem ch20_minimizer_existsUnique (n p E dx : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0) :
    ∃! dT : Vec3, Ch20Feasible n p E dx dT ∧
      ∀ v : Vec3, Ch20Feasible n p E dx v → normSquared dT ≤ normSquared v := by
  refine ⟨ch7TransverseLift n p E dx, ⟨ch20_feasible_exists n p E dx hn hE, ?_⟩, ?_⟩
  · intro v hv
    exact ch20_lift_minimal n p E dx v hn hE hv
  · intro v hv
    apply (ch20_lift_equal_iff n p E dx v hn hE hv.1).mp
    exact le_antisymm (hv.2 _ (ch20_feasible_exists n p E dx hn hE))
      (ch20_lift_minimal n p E dx v hn hE hv.1)

/-- 非一意性の具体例。n=e0,E=e1,p=e0,dx=e0 に対し −e1 と −e1+e2。 -/
theorem ch20_feasible_nonunique_example :
    ∃ u v : Vec3, u ≠ v ∧ Ch20Feasible (axis 0) (axis 0) (axis 1) (axis 0) u ∧
      Ch20Feasible (axis 0) (axis 0) (axis 1) (axis 0) v := by
  refine ⟨vec3 0 (-1) 0, vec3 0 (-1) 1, ?_, ?_, ?_⟩
  · intro h
    have he := congrFun h (2 : Fin 3)
    norm_num [vec3] at he
  · norm_num [Ch20Feasible, axis, vec3, dot3]
  · norm_num [Ch20Feasible, axis, vec3, dot3]

/-- 元の接続の同時変位は、位相一致のもとで空間位相を二重に数える。 -/
theorem ch20_joint_matched_phase (b : ModelParameters) (z : PhasePoint) (dx dT : Vec3)
    (h : -dot3 (temporalEnergy z) dT = dot3 z.2.1 dx) :
    ch20Transport b z (ch20JointTangent dx dT) = phase (2*dot3 z.2.1 dx/b.hbar) := by
  rw [ch20_joint_transport]
  congr 1
  rw [show dot3 z.2.1 dx-dot3 (temporalEnergy z) dT = 2*dot3 z.2.1 dx by linarith]

/-! ## 20.5　自由質量殻の Hamiltonian 流との比較 -/

/-- C=(c²|p|²+μ²−|P|²)/2 の座標微分。P=−E。 -/
def ch20ConstraintDifferential (b : ModelParameters) (z v : PhasePoint) : ℝ :=
  b.lightSpeed^2 * dot3 z.2.1 v.2.1 - dot3 z.2.2 v.2.2

/-- 実際の直線に沿う C の一次係数と二次係数を検査する。 -/
theorem ch20_constraint_expansion (b : ModelParameters) (z v : PhasePoint) (t : ℝ) :
    freeMassConstraint b (z+t • v).2.1 (temporalEnergy (z+t • v)) =
      freeMassConstraint b z.2.1 (temporalEnergy z) + t*ch20ConstraintDifferential b z v +
      t^2*(b.lightSpeed^2*normSquared v.2.1-normSquared v.2.2)/2 := by
  rcases z with ⟨⟨x,T⟩,p,P⟩
  rcases v with ⟨⟨dx,dT⟩,dp,dP⟩
  simp [freeMassConstraint, temporalEnergy, ch20ConstraintDifferential, normSquared, dot3,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- 直線上の制約の微分を実際に計算する。 -/
theorem ch20_constraint_directional_deriv
    (b : ModelParameters) (z v : PhasePoint) :
    HasDerivAt
      (fun t : ℝ =>
        freeMassConstraint b (z+t • v).2.1
          (temporalEnergy (z+t • v)))
      (ch20ConstraintDifferential b z v) 0 := by
  let A :=
    freeMassConstraint b z.2.1 (temporalEnergy z)
  let B :=
    ch20ConstraintDifferential b z v
  let D :=
    (b.lightSpeed^2*normSquared v.2.1
      -normSquared v.2.2)/2

  have he :
      (fun t : ℝ =>
        freeMassConstraint b (z+t • v).2.1
          (temporalEnergy (z+t • v))) =
      fun t => A+t*B+t^2*D := by
    funext t
    rw [ch20_constraint_expansion]
    dsimp only [A, B, D]
    ring

  rw [he]

  have h1 :
      HasDerivAt (fun t : ℝ => A+t*B) B 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A

  have h2 :
      HasDerivAt (fun t : ℝ => t^2*D) 0 0 := by
    simpa [pow_two] using
      ((hasDerivAt_id (0 : ℝ)).mul
        (hasDerivAt_id (0 : ℝ))).mul_const D

  convert h1.add h2 using 1 <;>
    simp [B] <;> ring

/-- i_X Ω=dC という符号規約での自由制約流。 -/
def ch20ConstraintField (b : ModelParameters) (z : PhasePoint) : PhasePoint :=
  ((b.lightSpeed^2 • z.2.1, -z.2.2),(0,0))

theorem ch20_hamiltonian_equation (b : ModelParameters) (z v : PhasePoint) :
    canonicalTwoForm (ch20ConstraintField b z) v = ch20ConstraintDifferential b z v := by
  simp [ch20ConstraintField, ch20ConstraintDifferential, canonicalTwoForm, dot3,
    Pi.smul_apply, smul_eq_mul] <;> ring

theorem ch20_hamiltonian_unique (b : ModelParameters) (z X : PhasePoint)
    (h : ∀ v, canonicalTwoForm X v = ch20ConstraintDifferential b z v) :
    X = ch20ConstraintField b z := by
  apply sub_eq_zero.mp
  apply canonicalTwoForm_nondegenerate
  intro v
  have he : X-ch20ConstraintField b z = X+(-1 : ℝ) • ch20ConstraintField b z := by
    simp [sub_eq_add_neg]
  rw [he, canonicalTwoForm_add_left, canonicalTwoForm_smul_left, h v, ch20_hamiltonian_equation]
  ring

def ch20ConstraintFlow (b : ModelParameters) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  ((z.1.1+t • (b.lightSpeed^2 • z.2.1), z.1.2+t • (-z.2.2)),z.2)

theorem ch20_flow_shell (b : ModelParameters) (t : ℝ) :
    PreservesFreeShell b (ch20ConstraintFlow b t) := by
  intro z hz
  exact hz

theorem ch20_flow_law (b : ModelParameters) (s t : ℝ) (z : PhasePoint) :
    ch20ConstraintFlow b s (ch20ConstraintFlow b t z) = ch20ConstraintFlow b (s+t) z := by
  rcases z with ⟨⟨x,T⟩,p,P⟩
  apply Prod.ext
  · apply Prod.ext
    · change (x+t • (b.lightSpeed^2 • p))+s • (b.lightSpeed^2 • p) =
        x+(s+t) • (b.lightSpeed^2 • p)
      rw [add_smul]
      abel
    · change (T+t • (-P))+s • (-P) = T+(s+t) • (-P)
      rw [add_smul]
      abel
  · rfl

theorem ch20_theta_constraintField (b : ModelParameters) (z : PhasePoint) :
    canonicalOneForm z (ch20ConstraintField b z) =
      b.lightSpeed^2*normSquared z.2.1-normSquared (temporalEnergy z) := by
  simp [canonicalOneForm, ch20ConstraintField, temporalEnergy, normSquared, dot3,
    Pi.smul_apply, smul_eq_mul] <;> ring

theorem ch20_shell_theta (b : ModelParameters) (z : PhasePoint) (hs : phasePointOnShell b z) :
    canonicalOneForm z (ch20ConstraintField b z) = -b.massParameter^2 := by
  rw [ch20_theta_constraintField]
  have h := (freeMassShell_iff b z.2.1 (temporalEnergy z)).mp hs
  linarith

/-- 自由流上の水平角度速度は質量殻で −μ²/ℏ。パラメータは時計ではない。 -/
theorem ch20_shell_horizontal_rate (b : ModelParameters) (z : PhasePoint)
    (hs : phasePointOnShell b z) :
    Ch20Horizontal b z (ch20ConstraintField b z) (-b.massParameter^2/b.hbar) := by
  apply (ch20_horizontal_iff b _ _ _).mpr
  rw [ch20_shell_theta b z hs]

/-- 自由制約流に沿う相対接続の符号は、元の正準接続と異なる。 -/
theorem ch20_flow_relative_sum (b : ModelParameters) (z : PhasePoint) :
    dot3 z.2.1 (ch20ConstraintField b z).1.1 +
      dot3 (temporalEnergy z) (ch20ConstraintField b z).1.2 =
        b.lightSpeed^2*normSquared z.2.1 + normSquared (temporalEnergy z) := by
  simp [ch20ConstraintField, temporalEnergy, normSquared, dot3,
    Pi.smul_apply, smul_eq_mul] <;> ring

/-- μ>0 の自由質量殻上では自由流そのものは式(4.3)を満たさない。 -/
theorem ch20_massive_flow_not_transfer (b : ModelParameters) (z : PhasePoint)
    (hm : 0 < b.massParameter) (hs : phasePointOnShell b z) :
    ¬ (-dot3 (temporalEnergy z) (ch20ConstraintField b z).1.2 =
      dot3 z.2.1 (ch20ConstraintField b z).1.1) := by
  intro h
  have he := ch20_flow_relative_sum b z
  have hh := (freeMassShell_iff b z.2.1 (temporalEnergy z)).mp hs
  have hp := mul_nonneg (sq_nonneg b.lightSpeed) (normSquared_nonneg z.2.1)
  have hm2 := sq_pos_of_ne_zero (ne_of_gt hm)
  linarith

/-! ## 20.6　正準性の反例・多モードの障害と周期 -/

/-- 運動量依存の時間シフトの最も簡単な反例（線形 shear）。
    dx=e0,n=e0,E=e1 の最小 lift は −p0 e1 になる。
    ここではその p 依存性だけを全空間へ延長した比較変換を検査する。 -/
def ch20MomentumShear (z : PhasePoint) : PhasePoint :=
  ((z.1.1, z.1.2 - (z.2.1 0) • axis 1), z.2)

theorem ch20_shear_shell (b : ModelParameters) : PreservesFreeShell b ch20MomentumShear := by
  intro z hz
  exact hz

/-- 変換は線形なので、同じ式が接ベクトルへの作用である。 -/
theorem ch20_shear_add (u v : PhasePoint) :
    ch20MomentumShear (u+v) = ch20MomentumShear u+ch20MomentumShear v := by
  rcases u with ⟨⟨x,T⟩,p,P⟩
  rcases v with ⟨⟨y,S⟩,q,Q⟩
  change ((x+y, T+S-(p 0+q 0) • axis 1),(p+q,P+Q)) =
    ((x+y,(T-(p 0) • axis 1)+(S-(q 0) • axis 1)),(p+q,P+Q))
  rw [add_smul]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · abel
  · rfl

theorem ch20_shear_smul (r : ℝ) (u : PhasePoint) :
    ch20MomentumShear (r • u) = r • ch20MomentumShear u := by
  rcases u with ⟨⟨x,T⟩,p,P⟩
  change ((r • x, r • T-(r*p 0) • axis 1),(r • p,r • P)) =
    ((r • x,r • (T-(p 0) • axis 1)),(r • p,r • P))
  rw [smul_sub, smul_smul]

theorem ch20_shear_not_canonical :
    ¬ (∀ u v : PhasePoint, canonicalTwoForm (ch20MomentumShear u) (ch20MomentumShear v) =
      canonicalTwoForm u v) := by
  intro h
  have he := h (pCoeff 0) (PCoeff 1)
  norm_num [ch20MomentumShear, canonicalTwoForm, pCoeff, PCoeff, axis, dot3,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he

/-- 位相を満たす最小 lift と共通線形 lift の存在は別問題。 -/
theorem ch20_common_relative_obstruction {I : Type} (n : Vec3) (hn : Ch6UnitDirection n)
    (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3) (hf : ∀ dx, dot3 n (F dx) = 0)
    (hs : Ch17Separates p) :
    ¬ (∀ i j dx, -dot3 (E i-E j) (F dx) = dot3 (p i-p j) dx) :=
  ch17_fixed_three_obstruction n hn p E F hf hs

/-- 最小 lift による時間側指標と空間比較指標の周期集合の一致。 -/
theorem ch20_minimal_lift_period_iff (b : ModelParameters) (n p E v : Vec3)
    (hn : Ch6UnitDirection n) (hE : normSquared (ch6TransversePart n E) ≠ 0) (L : ℝ) :
    (∀ s, temporalCharacter b E (ch7TransverseLift n p E ((s+L) • v)) =
      temporalCharacter b E (ch7TransverseLift n p E (s • v))) ↔
        Ch7RayPeriod b (dot3 p v) L :=
  ch7_transfer_period_iff b p E v (ch7TransverseLift n p E)
    (ch7_transverse_lift_transfer n p E hn hE) L

/-- q=p·v>0 の場合の最小正周期。相対接続＋固定時計＋最小化を入力とする。 -/
theorem ch20_minimal_lift_wavelength (b : ModelParameters) (n p E v : Vec3)
    (hn : Ch6UnitDirection n) (hE : normSquared (ch6TransversePart n E) ≠ 0)
    (hq : 0 < dot3 p v) :
    let L := ch7Wavelength b (dot3 p v)
    0 < L ∧
    (∀ s, temporalCharacter b E (ch7TransverseLift n p E ((s+L) • v)) =
      temporalCharacter b E (ch7TransverseLift n p E (s • v))) ∧
    ∀ l : ℝ, 0 < l →
      (∀ s, temporalCharacter b E (ch7TransverseLift n p E ((s+l) • v)) =
        temporalCharacter b E (ch7TransverseLift n p E (s • v))) → L ≤ l := by
  dsimp only
  refine ⟨ch7_wavelength_pos b _ hq, ?_, ?_⟩
  · exact (ch20_minimal_lift_period_iff b n p E v hn hE _).mpr
      (ch7_wavelength_period b _ (ne_of_gt hq))
  · intro l hl hp
    exact ch7_wavelength_minimal b _ l hq hl
      ((ch20_minimal_lift_period_iff b n p E v hn hE l).mp hp)

/-! ## 20.7　未決仕様と公理依存監査 -/

/-- 物理的な相互作用から得られる共通 lift の検査仕様。
    ∃ の非自明性と実位置の較正を要求する。定義であり成立定理ではない。 -/
def Ch20PhysicalBridgeGoal {S : Type} (physical : S → Prop)
    (pos timeCoord : S → Vec3) (clock : S → ℝ) (actual : Vec3 → S → S)
    (p E : S → Vec3) : Prop :=
  (∃ s, physical s ∧ p s ≠ 0) ∧
  (∀ s, physical s → actual 0 s = s) ∧
  ∀ s dx dy, physical s → physical (actual dx s) ∧
    actual (dx+dy) s = actual dx (actual dy s) ∧
    pos (actual dx s) = pos s + dx ∧ clock (actual dx s) = clock s ∧
    p (actual dx s) = p s ∧ E (actual dx s) = E s ∧
    -dot3 (E s) (timeCoord (actual dx s)-timeCoord s) = dot3 (p s) dx

/-- 条件付き統合：幾何学的位相・唯一最小 lift・自由流の反例を区別する。 -/
theorem ch20_bridge_certificate (b : ModelParameters) (n p E dx : Vec3)
    (hn : Ch6UnitDirection n) (hE : normSquared (ch6TransversePart n E) ≠ 0) :
    (∀ z u v, ch20Curvature b z u v = canonicalTwoForm u v/b.hbar) ∧
    Ch20Feasible n p E dx (ch7TransverseLift n p E dx) ∧
    (∀ v, Ch20Feasible n p E dx v →
      normSquared (ch7TransverseLift n p E dx) ≤ normSquared v) ∧
    temporalCharacter b E (ch7TransverseLift n p E dx) = ch7SpatialCharacter b p dx := by
  exact ⟨ch20_curvature b, ch20_feasible_exists n p E dx hn hE,
    fun v hv => ch20_lift_minimal n p E dx v hn hE hv,
    ch7_transfer_character b p E (ch7TransverseLift n p E)
      (ch7_transverse_lift_transfer n p E hn hE) dx⟩

-- 以下はコンパイル時の監査命令であり、監査実行結果ではない。
#print axioms ch20_theta_directional_deriv
#print axioms ch20_curvature
#print axioms ch20_horizontal_existsUnique
#print axioms ch20_lineAction_deriv
#print axioms ch20_line_horizontal
#print axioms ch20_spatial_transport
#print axioms ch20_temporal_transport
#print axioms ch20_horizontal_any_temporal
#print axioms ch20_rectangle_action
#print axioms ch20_rectangle_curvature
#print axioms ch20_fixed_momenta_rectangle
#print axioms ch20_nontrivial_rectangle
#print axioms ch20_fixed_momenta_open_gauge
#print axioms ch20_gauge_rectangle
#print axioms ch20_relative_transfer_iff
#print axioms ch20_relative_phase_period
#print axioms ch20_zero_transverse_feasible_iff
#print axioms ch20_lift_pythagoras
#print axioms ch20_minimizer_existsUnique
#print axioms ch20_feasible_nonunique_example
#print axioms ch20_joint_matched_phase
#print axioms ch20_constraint_expansion
#print axioms ch20_constraint_directional_deriv
#print axioms ch20_hamiltonian_equation
#print axioms ch20_hamiltonian_unique
#print axioms ch20_flow_shell
#print axioms ch20_flow_law
#print axioms ch20_shell_theta
#print axioms ch20_massive_flow_not_transfer
#print axioms ch20_shear_shell
#print axioms ch20_shear_not_canonical
#print axioms ch20_common_relative_obstruction
#print axioms ch20_minimal_lift_wavelength
#print axioms ch20_bridge_certificate

end TemporalReconstruction
