module

public import PhaseSpace.Ch06_RelationalClock

/-!
# 第三部　時間的構造からの空間的量子性の導出
# 第七章　古典時刻固定下の時間的位相と空間的並進
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応する Mathlib を想定。実コンパイルは未確認。
第一〜第六章を継承する。古典時刻を三次元時間の特定成分に固定しない。

### 継承と比較条件
F1–F4, B1–B4, G1–G3, R1–R4 は先行章の区分を継承する。
H1. 物理的な時計読みは一般の状態 S 上の実数値関数とする候補を比較する。
    読みの存在・物理的較正は別問題。座標射影は特殊例であり基礎仮定ではない。
H2. 空間変位 dx に時間的変位 F(dx) を対応させる候補を検討する。
    線形でモード共通の F を特に比較する。結合自体を物理法則として仮定しない。
H3. 位相対応の検査対象は第一章の時間指標と、運動量 p による比較指標
    exp(i p·dx/ℏ)。後者を独立の空間波動関数として採用しない。
    一致する結合が物理的に実現することは未証明。

### 証明範囲
一般時計読出しの保存とその合成、固定変位の自由質量殻・正準形式との整合、
単一モードの横方向 lift の構成と非一意性、モード間の共通 lift の必要条件、
相対位相と共通位相の区別、線形射影時計における三方向の障害、
候補指標が成立する場合の基本周期（de Broglie 型波長）、有限ブロック確率の不変性。
同じ古典ラベルでは運動量 p が共通なので、そのラベル内で絶対位相対応を
全モードに要求すると内部相対位相は消える。異なる p のモードを持つ比較族を
第二章の単一古典ブロック内の物理状態と混同しない。
時計の物理実装、空間との結合の起源、位置干渉、空間CCR、古典時間の矢は未証明。

実行：lake build +PhaseSpace.Ch07_TemporalSpatialPhase
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 7.1　射影に依存しない時計固定条件 -/

/-- 状態 S は量子的相関や時計記録を含み得る。時刻を座標に還元しない。 -/
def Ch7KeepsRead {S : Type} (read : S → ℝ) (U : S → S) : Prop :=
  ∀ s, read (U s) = read s

theorem ch7_read_id {S : Type} (read : S → ℝ) : Ch7KeepsRead read id := by
  intro s
  rfl

theorem ch7_read_compose {S : Type} (read : S → ℝ) (U V : S → S)
    (hU : Ch7KeepsRead read U) (hV : Ch7KeepsRead read V) :
    Ch7KeepsRead read (fun s => U (V s)) := by
  intro s
  exact (hU (V s)).trans (hV s)

theorem ch7_read_inverse {S : Type} (read : S → ℝ) (U V : S → S)
    (hU : Ch7KeepsRead read U) (hUV : ∀ s, U (V s) = s) : Ch7KeepsRead read V := by
  intro s
  calc
    read (V s) = read (U (V s)) := (hU (V s)).symm
    _ = read s := congrArg read (hUV s)

/-- 比較用の変位族。実際の操作の指定は構成者に委ねる。 -/
def Ch7FixedReadAction {S : Type} (read : S → ℝ) (U : Vec3 → S → S) : Prop :=
  ∀ dx, Ch7KeepsRead read (U dx)

/-- 状態の読みから得た位置の変化が dx になるという検査仕様。 -/
def Ch7PositionCovariant {S : Type} (pos : S → SpaceCoordinates)
    (U : Vec3 → S → S) : Prop := ∀ dx s, pos (U dx s) = pos s + dx

/-- 変位操作の群法則。時間経過の群とは別。 -/
def Ch7TranslationLaw {S : Type} (U : Vec3 → S → S) : Prop :=
  (∀ s, U 0 s = s) ∧ ∀ dx dy s, U (dx+dy) s = U dx (U dy s)

/-! ## 7.2　正準座標上の候補変位
F は固定した線形写像。運動量を変えない座標の平行移動である。
状態依存・モード依存の変位には以下の正準的整合性を自動的には適用しない。
-/

def ch7JointTranslate (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (z : PhasePoint) : PhasePoint :=
  ((z.1.1 + dx, z.1.2 + F dx), z.2)

theorem ch7_translate_position (F : Vec3 →ₗ[ℝ] Vec3) :
    Ch7PositionCovariant (fun z : PhasePoint => z.1.1) (ch7JointTranslate F) := by
  intro dx z
  rfl

theorem ch7_translate_law (F : Vec3 →ₗ[ℝ] Vec3) :
    Ch7TranslationLaw (ch7JointTranslate F) := by
  constructor
  · rintro ⟨⟨x,T⟩,p,P⟩
    simp [ch7JointTranslate]
  · intro dx dy z
    change ((z.1.1+(dx+dy), z.1.2+F (dx+dy)), z.2) =
      ((z.1.1+dy+dx, z.1.2+F dy+F dx), z.2)
    rw [map_add]
    have hx : z.1.1+(dx+dy) = z.1.1+dy+dx := by abel
    have ht : z.1.2+(F dx+F dy) = z.1.2+F dy+F dx := by abel
    rw [hx, ht]

theorem ch7_translate_preserves_energy (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (z : PhasePoint) :
    temporalEnergy (ch7JointTranslate F dx z) = temporalEnergy z := rfl

theorem ch7_translate_preserves_shell (b : ModelParameters) (F : Vec3 →ₗ[ℝ] Vec3)
    (dx : Vec3) : PreservesFreeShell b (ch7JointTranslate F dx) := by
  intro z hz
  exact hz

/-- 平行移動は接ベクトルを変えないので、定数係数の正準一形式も不変。 -/
theorem ch7_translate_oneForm (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (z v : PhasePoint) :
    canonicalOneForm (ch7JointTranslate F dx z) v = canonicalOneForm z v := rfl

/-- 差分の恒等性。固定平行移動の接写像が恒等であることの代数的確認。 -/
theorem ch7_translate_difference (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (z w : PhasePoint) :
    ch7JointTranslate F dx z - ch7JointTranslate F dx w = z-w := by
  rcases z with ⟨⟨x,T⟩,p,P⟩
  rcases w with ⟨⟨y,S⟩,q,Q⟩
  change ((x+dx-(y+dx), T+F dx-(S+F dx)), (p-q,P-Q)) =
    ((x-y,T-S),(p-q,P-Q))
  have hx : x+dx-(y+dx) = x-y := by abel
  have ht : T+F dx-(S+F dx) = T-S := by abel
  rw [hx, ht]

theorem ch7_translate_twoForm_difference (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3)
    (z w v y : PhasePoint) :
    canonicalTwoForm (ch7JointTranslate F dx z - ch7JointTranslate F dx w)
      (ch7JointTranslate F dx v - ch7JointTranslate F dx y) =
      canonicalTwoForm (z-w) (v-y) := by
  rw [ch7_translate_difference, ch7_translate_difference]

/-- 射影時計は一般読出しの特殊例。 -/
theorem ch7_projection_fixed_iff (n : Vec3) (F : Vec3 →ₗ[ℝ] Vec3) :
    Ch7FixedReadAction (fun z : PhasePoint => clockProjection n z.1.2)
      (ch7JointTranslate F) ↔ ∀ dx, dot3 n (F dx) = 0 := by
  constructor
  · intro h dx
    have he := h dx (0 : PhasePoint)
    change clockProjection n ((0 : Vec3) + F dx) = clockProjection n 0 at he
    exact (ch6_clock_fixed_iff n 0 (F dx)).mp he
  · intro h dx z
    change clockProjection n (z.1.2 + F dx) = clockProjection n z.1.2
    exact (ch6_clock_fixed_iff n z.1.2 (F dx)).mpr (h dx)

/-! ## 7.3　単一モードの位相対応と横方向 lift
比較指標は運動量に対応する位相の検査用定義であって空間波動関数ではない。
-/

def ch7SpatialPhase (b : ModelParameters) (p dx : Vec3) : ℝ := dot3 p dx / b.hbar

def ch7SpatialCharacter (b : ModelParameters) (p dx : Vec3) : ℂ :=
  phase (ch7SpatialPhase b p dx)

theorem ch7_phase_match_iff (b : ModelParameters) (p E dT dx : Vec3) :
    temporalPhase b E dT = ch7SpatialPhase b p dx ↔ -dot3 E dT = dot3 p dx := by
  unfold temporalPhase ch7SpatialPhase
  constructor
  · intro h
    exact (div_left_inj₀ (ne_of_gt b.hbar_pos)).mp h
  · intro h
    rw [h]

theorem ch7_transfer_character (b : ModelParameters) (p E : Vec3) (F : Vec3 → Vec3)
    (h : PhaseTransferGoal p E F) (dx : Vec3) :
    temporalCharacter b E (F dx) = ch7SpatialCharacter b p dx := by
  unfold temporalCharacter ch7SpatialCharacter
  rw [(ch7_phase_match_iff b p E (F dx) dx).mpr (h dx)]

/-- 横方向エネルギーが零でないときの、横方向エネルギーに平行な候補。 -/
def ch7TransverseLift (n p E : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun := fun dx => (-dot3 p dx / normSquared (ch6TransversePart n E)) • ch6TransversePart n E
  map_add' := by
    intro x y
    change (-dot3 p (x+y) / normSquared (ch6TransversePart n E)) • ch6TransversePart n E =
      (-dot3 p x / normSquared (ch6TransversePart n E)) • ch6TransversePart n E +
      (-dot3 p y / normSquared (ch6TransversePart n E)) • ch6TransversePart n E
    rw [dot3_add_right, neg_add, add_div, add_smul]
  map_smul' := by
    intro a x
    change (-dot3 p (a • x) / normSquared (ch6TransversePart n E)) • ch6TransversePart n E =
      a • ((-dot3 p x / normSquared (ch6TransversePart n E)) • ch6TransversePart n E)
    rw [dot3_smul_right, smul_smul]
    have hs : -(a * dot3 p x) / normSquared (ch6TransversePart n E) =
        a * (-dot3 p x / normSquared (ch6TransversePart n E)) := by ring
    rw [hs]

theorem ch7_transverse_energy_dot (n E : Vec3) (hn : Ch6UnitDirection n) :
    dot3 E (ch6TransversePart n E) = normSquared (ch6TransversePart n E) := by
  have hd := ch6_transverse_decomposition n E
  have ho := ch6_transverse_orthogonal n E hn
  calc
    dot3 E (ch6TransversePart n E) =
        dot3 ((dot3 n E) • n + ch6TransversePart n E) (ch6TransversePart n E) :=
      congrArg (fun v => dot3 v (ch6TransversePart n E)) hd
    _ = normSquared (ch6TransversePart n E) := by
      rw [dot3_add_left, dot3_smul_left, ho, mul_zero, zero_add] <;> rfl

theorem ch7_transverse_lift_clock (n p E : Vec3) (hn : Ch6UnitDirection n) (dx : Vec3) :
    dot3 n (ch7TransverseLift n p E dx) = 0 := by
  change dot3 n ((-dot3 p dx / normSquared (ch6TransversePart n E)) •
    ch6TransversePart n E) = 0
  rw [dot3_smul_right, ch6_transverse_orthogonal n E hn, mul_zero]

theorem ch7_transverse_lift_transfer (n p E : Vec3) (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n E) ≠ 0) :
    PhaseTransferGoal p E (ch7TransverseLift n p E) := by
  intro dx
  change -dot3 E ((-dot3 p dx / normSquared (ch6TransversePart n E)) •
    ch6TransversePart n E) = dot3 p dx
  rw [dot3_smul_right, ch7_transverse_energy_dot n E hn]
  field_simp [hE] <;> ring

/-- E が時計方向に平行な場合、固定射影時計のもとでは非零の位相移動が不可能。 -/
theorem ch7_aligned_no_transfer (n p E : Vec3) (a : ℝ) (hE : E = a • n)
    (F : Vec3 → Vec3) (hf : ∀ dx, dot3 n (F dx) = 0)
    (dx : Vec3) (hp : dot3 p dx ≠ 0) : ¬ PhaseTransferGoal p E F := by
  apply ch3_aligned_clock_no_transfer E p F _ dx hp
  intro x
  rw [hE, dot3_smul_left, hf x, mul_zero]

/-- 同時に時計と位相を保つ方向を加えても同じ対応が成立する。 -/
theorem ch7_lift_freedom (n p E : Vec3) (F W : Vec3 → Vec3)
    (hf : ∀ dx, dot3 n (F dx) = 0) (ht : PhaseTransferGoal p E F)
    (hwn : ∀ dx, dot3 n (W dx) = 0) (hwE : ∀ dx, dot3 E (W dx) = 0) :
    (∀ dx, dot3 n (F dx + W dx) = 0) ∧
    PhaseTransferGoal p E (fun dx => F dx + W dx) := by
  refine ⟨?_, ch3_transverse_freedom p E F W ht hwE⟩
  intro dx
  rw [dot3_add_right, hf dx, hwn dx, add_zero]

/-! ## 7.4　共通 lift と相対位相
一般には p_i は比較用の運動量族。古典ラベルを跨ぐ量子重ね合わせを仮定しない。
絶対位相の一致は相対位相の一致より強い。
-/

def Ch7CommonTransfer {I : Type} (p E : I → Vec3) (F : Vec3 → Vec3) : Prop :=
  ∀ i, PhaseTransferGoal (p i) (E i) F

def Ch7RelativeTransfer {I : Type} (p E : I → Vec3) (F : Vec3 → Vec3) : Prop :=
  ∀ i j dx, -dot3 (E i-E j) (F dx) = dot3 (p i-p j) dx

theorem ch7_dot_sub_left (u v w : Vec3) : dot3 (u-v) w = dot3 u w-dot3 v w := by
  rw [dot3_comm (u-v) w, ch6_dot_sub_right, dot3_comm w u, dot3_comm w v]

theorem ch7_common_implies_relative {I : Type} (p E : I → Vec3) (F : Vec3 → Vec3)
    (h : Ch7CommonTransfer p E F) : Ch7RelativeTransfer p E F := by
  intro i j dx
  rw [ch7_dot_sub_left, ch7_dot_sub_left]
  have hi := h i dx
  have hj := h j dx
  linarith

/-- 一つの基準モードからの相対位相を合わせれば全ての対が一致する。 -/
theorem ch7_relative_anchor_iff {I : Type} (p E : I → Vec3) (F : Vec3 → Vec3) (i₀ : I) :
    Ch7RelativeTransfer p E F ↔
      ∀ i dx, -dot3 (E i-E i₀) (F dx) = dot3 (p i-p i₀) dx := by
  constructor
  · intro h i dx
    exact h i i₀ dx
  · intro h i j dx
    have hi := h i dx
    have hj := h j dx
    rw [ch7_dot_sub_left, ch7_dot_sub_left] at hi hj ⊢
    linarith

/-- 基準モードの絶対位相も合えば、全絶対位相が一致する。 -/
theorem ch7_relative_and_anchor_common {I : Type} (p E : I → Vec3) (F : Vec3 → Vec3)
    (i₀ : I) (hr : Ch7RelativeTransfer p E F) (ha : PhaseTransferGoal (p i₀) (E i₀) F) :
    Ch7CommonTransfer p E F := by
  intro i dx
  have hi := hr i i₀ dx
  rw [ch7_dot_sub_left, ch7_dot_sub_left] at hi
  have hj := ha dx
  linarith

/-- 相対位相の実数表示。 -/
theorem ch7_relative_phase {I : Type} (b : ModelParameters) (p E : I → Vec3)
    (F : Vec3 → Vec3) (h : Ch7RelativeTransfer p E F) (i j : I) (dx : Vec3) :
    temporalPhase b (E i) (F dx) - temporalPhase b (E j) (F dx) =
      ch7SpatialPhase b (p i-p j) dx := by
  have he := h i j dx
  rw [ch7_dot_sub_left] at he
  unfold temporalPhase ch7SpatialPhase
  rw [← sub_div]
  have hn : -dot3 (E i) (F dx) - -dot3 (E j) (F dx) = dot3 (p i-p j) dx := by
    linarith
  rw [hn]

/-- 一般の混合ブロックでも非対角成分に相対位相が掛かる。 -/
theorem ch7_rephase_relative_entry {I : Type} (b : ModelParameters) (E : I → Vec3)
    (dT : Vec3) (A : Ch2Matrix I) (i j : I) :
    ch2RephaseMatrix (fun k => temporalCharacter b (E k) dT) A i j =
      phase (temporalPhase b (E i) dT - temporalPhase b (E j) dT) * A i j := by
  change phase (temporalPhase b (E i) dT) * A i j *
      star (phase (temporalPhase b (E j) dT)) = _
  rw [ch6_star_phase, sub_eq_add_neg, phase_add]
  ring

theorem ch7_relative_matrix_transfer {I : Type} (b : ModelParameters) (p E : I → Vec3)
    (F : Vec3 → Vec3) (h : Ch7RelativeTransfer p E F) (A : Ch2Matrix I) (i j : I) (dx : Vec3) :
    ch2RephaseMatrix (fun k => temporalCharacter b (E k) (F dx)) A i j =
      ch7SpatialCharacter b (p i-p j) dx * A i j := by
  rw [ch7_rephase_relative_entry, ch7_relative_phase b p E F h i j dx] <;> rfl

/-- 同一の古典ラベル内で p が共通なら、全モードの位相対応は相対位相を消す。
    単純な共通 lift を採用する際の重要な制限。 -/
theorem ch7_same_momentum_relative_trivial {I : Type} (b : ModelParameters) (p : Vec3)
    (E : I → Vec3) (F : Vec3 → Vec3)
    (h : Ch7RelativeTransfer (fun _ : I => p) E F) (A : Ch2Matrix I) (dx : Vec3) :
    ch2RephaseMatrix (fun k => temporalCharacter b (E k) (F dx)) A = A := by
  funext i j
  rw [ch7_relative_matrix_transfer b (fun _ : I => p) E F h A i j dx]
  simp [ch7SpatialCharacter, ch7SpatialPhase, phase]

/-- 二モードの比較族。古典ラベルを跨ぐ量子重ね合わせではない。 -/
def ch7BinaryFamily (x y : Vec3) (i : Fin 2) : Vec3 := if i = 0 then x else y

/-- 相対運動量と相対エネルギーに対し、共通の横方向 lift を構成する。
    二モードの絶対位相を合わせることまでは要求しない。 -/
theorem ch7_two_mode_relative_lift (n p₀ p₁ E₀ E₁ : Vec3)
    (hn : Ch6UnitDirection n)
    (hE : normSquared (ch6TransversePart n (E₁-E₀)) ≠ 0) :
    ∃ F : Vec3 →ₗ[ℝ] Vec3, (∀ dx, dot3 n (F dx) = 0) ∧
      Ch7RelativeTransfer (ch7BinaryFamily p₀ p₁) (ch7BinaryFamily E₀ E₁) F := by
  let F := ch7TransverseLift n (p₁-p₀) (E₁-E₀)
  have ht : PhaseTransferGoal (p₁-p₀) (E₁-E₀) F :=
    ch7_transverse_lift_transfer n (p₁-p₀) (E₁-E₀) hn hE
  refine ⟨F, ch7_transverse_lift_clock n (p₁-p₀) (E₁-E₀) hn, ?_⟩
  apply (ch7_relative_anchor_iff (ch7BinaryFamily p₀ p₁) (ch7BinaryFamily E₀ E₁) F 0).mpr
  intro i dx
  by_cases hi : i = 0
  · subst i
    simp
  · simpa [ch7BinaryFamily, hi] using ht dx

/-- 非零の相対運動量があれば、対応指標に相対符号反転を生じる変位が存在。
    A の当該非対角成分が非零なら候補操作で実際にその成分が変化する。 -/
theorem ch7_relative_nontrivial_entry {I : Type} (b : ModelParameters) (p E : I → Vec3)
    (F : Vec3 → Vec3) (h : Ch7RelativeTransfer p E F) (A : Ch2Matrix I) (i j : I)
    (hp : p i ≠ p j) (hA : A i j ≠ 0) :
    ∃ dx : Vec3, ch2RephaseMatrix (fun k => temporalCharacter b (E k) (F dx)) A i j ≠ A i j := by
  let q := p i-p j
  have hq : q ≠ 0 := sub_ne_zero.mpr hp
  have hn : normSquared q ≠ 0 := by
    intro hz
    exact hq (dot3_self_eq_zero q hz)
  let dx := (Real.pi*b.hbar/normSquared q) • q
  have hphase : ch7SpatialPhase b q dx = Real.pi := by
    unfold ch7SpatialPhase
    dsimp only [dx]
    rw [dot3_smul_right]
    change (Real.pi*b.hbar/normSquared q * normSquared q)/b.hbar = Real.pi
    rw [div_mul_cancel₀ _ hn]
    field_simp [ne_of_gt b.hbar_pos] <;> ring
  refine ⟨dx, ?_⟩
  rw [ch7_relative_matrix_transfer b p E F h A i j dx]
  change phase (ch7SpatialPhase b q dx) * A i j ≠ A i j
  rw [hphase, ch6_phase_pi, neg_one_mul]
  intro he
  have hz : (2 : ℂ)*A i j = 0 := by linear_combination -he
  exact hA ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-! ## 7.5　共通線形 lift の必要条件と三方向の障害 -/

/-- 全相対運動量の差が空間変位を分離する場合、共通 lift は単射でなければならない。 -/
theorem ch7_relative_injective {I : Type} (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3)
    (h : Ch7RelativeTransfer p E F)
    (hsep : ∀ dx, (∀ i j, dot3 (p i-p j) dx = 0) → dx = 0) : Function.Injective F := by
  intro x y hxy
  have hz : F (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  apply sub_eq_zero.mp
  apply hsep
  intro i j
  have he := h i j (x-y)
  rw [hz, dot3_zero_right, neg_zero] at he
  exact he.symm

/-- 射影時計を固定する共通線形 lift では、相対運動量が三方向を分離することと両立しない。
    同次元線形空間の単射は全射という数学的事実を利用する。
    非線形・状態依存結合や一般の関係的時計に対する普遍的不可能性ではない。 -/
theorem ch7_three_direction_obstruction {I : Type} (n : Vec3) (hn : Ch6UnitDirection n)
    (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3) (hf : ∀ dx, dot3 n (F dx) = 0)
    (hsep : ∀ dx, (∀ i j, dot3 (p i-p j) dx = 0) → dx = 0) :
    ¬ Ch7RelativeTransfer p E F := by
  intro h
  have hi := ch7_relative_injective p E F h hsep
  have hs : Function.Surjective F := LinearMap.surjective_of_injective hi
  obtain ⟨x,hx⟩ := hs n
  have he := hf x
  rw [hx] at he
  change dot3 n n = 1 at hn
  linarith

/-- 相対運動量差の三方向分離の明示例：基準0と三つの単位ベクトル。 -/
def ch7ReferenceMomenta (i : Fin 4) : Vec3 :=
  if i = 0 then 0 else vec3 (if i = 1 then 1 else 0)
    (if i = 2 then 1 else 0) (if i = 3 then 1 else 0)

theorem ch7_reference_separates (dx : Vec3)
    (h : ∀ i j, dot3 (ch7ReferenceMomenta i-ch7ReferenceMomenta j) dx = 0) : dx = 0 := by
  have h0 := h 1 0
  have h1 := h 2 0
  have h2 := h 3 0
  rw [ch7_dot_sub_left] at h0 h1 h2
  norm_num [ch7ReferenceMomenta, vec3, dot3] at h0 h1 h2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## 7.6　候補並進指標の基本周期
方向 v に沿った変位 s v と q=p·v を比較する。
正方向 q>0 の場合に最小正周期を導く。これは実際の空間波の観測とは別。
-/

def ch7RayCharacter (b : ModelParameters) (q s : ℝ) : ℂ := phase (q*s/b.hbar)

def Ch7RayPeriod (b : ModelParameters) (q L : ℝ) : Prop :=
  ∀ s, ch7RayCharacter b q (s+L) = ch7RayCharacter b q s

theorem ch7_ray_spatial (b : ModelParameters) (p v : Vec3) (s : ℝ) :
    ch7SpatialCharacter b p (s • v) = ch7RayCharacter b (dot3 p v) s := by
  unfold ch7SpatialCharacter ch7SpatialPhase ch7RayCharacter
  rw [dot3_smul_right, mul_comm s (dot3 p v)]

theorem ch7_ray_period_iff (b : ModelParameters) (q L : ℝ) :
    Ch7RayPeriod b q L ↔ ∃ k : ℤ, q*L = 2*Real.pi*b.hbar*(k : ℝ) := by
  have he : ∀ s : ℝ, ch7RayCharacter b q s = ch4LineCharacter b (-q) s := by
    intro s
    unfold ch7RayCharacter ch4LineCharacter
    rw [neg_neg]
  have hp : Ch7RayPeriod b q L ↔ Ch4PeriodicMode b (-q) L := by
    unfold Ch7RayPeriod Ch4PeriodicMode
    simp_rw [he]
  rw [hp, ch4_periodic_quantization]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination -hk
  · rintro ⟨k,hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination -hk

def ch7Wavelength (b : ModelParameters) (q : ℝ) : ℝ := 2*Real.pi*b.hbar/q

theorem ch7_wavelength_pos (b : ModelParameters) (q : ℝ) (hq : 0 < q) :
    0 < ch7Wavelength b q := by
  unfold ch7Wavelength
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) b.hbar_pos) hq

theorem ch7_wavelength_period (b : ModelParameters) (q : ℝ) (hq : q ≠ 0) :
    Ch7RayPeriod b q (ch7Wavelength b q) := by
  apply (ch7_ray_period_iff b q _).mpr
  refine ⟨1, ?_⟩
  unfold ch7Wavelength
  push_cast <;> field_simp [hq] <;> ring

/-- 正の周期の中で最小。整数 k の正性から k≥1 を得る。 -/
theorem ch7_wavelength_minimal (b : ModelParameters) (q L : ℝ) (hq : 0 < q)
    (hL : 0 < L) (hp : Ch7RayPeriod b q L) : ch7Wavelength b q ≤ L := by
  obtain ⟨k,hk⟩ := (ch7_ray_period_iff b q L).mp hp
  have hA : 0 < 2*Real.pi*b.hbar := mul_pos (mul_pos (by norm_num) Real.pi_pos) b.hbar_pos
  have hkpos : 0 < (k : ℝ) := by
    by_contra hn
    have hneg : 2*Real.pi*b.hbar*(k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt hn)
    rw [← hk] at hneg
    exact (not_le_of_gt (mul_pos hq hL)) hneg
  have hkint : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℤ) ≤ k := by omega
  have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkone
  have hm := mul_le_mul_of_nonneg_left hkreal hA.le
  rw [mul_one, ← hk] at hm
  unfold ch7Wavelength
  apply (div_le_iff₀ hq).mpr
  simpa [mul_comm q L] using hm

/-- 非零運動量の方向 v=p/|p| における比較指標の波長。 -/
theorem ch7_momentum_direction (p : Vec3) (hp : p ≠ 0) :
    0 < energyMagnitude p ∧
      dot3 p ((energyMagnitude p)⁻¹ • p) = energyMagnitude p := by
  have hn : 0 < normSquared p := by
    apply lt_of_le_of_ne (normSquared_nonneg p)
    intro he
    apply hp
    exact dot3_self_eq_zero p he.symm
  have hM : 0 < energyMagnitude p := by
    unfold energyMagnitude
    exact Real.sqrt_pos.2 hn
  refine ⟨hM, ?_⟩
  rw [dot3_smul_right]
  change (energyMagnitude p)⁻¹ * normSquared p = energyMagnitude p
  rw [← energyMagnitude_sq p]
  field_simp [ne_of_gt hM] <;> ring

theorem ch7_momentum_wavelength (b : ModelParameters) (p : Vec3) (hp : p ≠ 0) :
    let v := (energyMagnitude p)⁻¹ • p
    let L := 2*Real.pi*b.hbar/energyMagnitude p
    0 < L ∧ (∀ s, ch7SpatialCharacter b p ((s+L) • v) = ch7SpatialCharacter b p (s • v)) ∧
      (∀ l : ℝ, 0 < l → (∀ s, ch7SpatialCharacter b p ((s+l) • v) =
        ch7SpatialCharacter b p (s • v)) → L ≤ l) := by
  dsimp only
  have hm := ch7_momentum_direction p hp
  refine ⟨ch7_wavelength_pos b _ hm.1, ?_, ?_⟩
  · intro s
    rw [ch7_ray_spatial, ch7_ray_spatial, hm.2]
    exact ch7_wavelength_period b _ (ne_of_gt hm.1) s
  · intro l hl hper
    apply ch7_wavelength_minimal b _ l hm.1 hl
    intro s
    have he := hper s
    rw [ch7_ray_spatial, ch7_ray_spatial, hm.2] at he
    exact he

/-- 位相対応を実現する候補 lift がある場合にだけ、時間側の指標に同じ周期が現れる。 -/
theorem ch7_transferred_wavelength (b : ModelParameters) (p E v : Vec3) (F : Vec3 → Vec3)
    (hf : PhaseTransferGoal p E F) (hq : 0 < dot3 p v) :
    ∀ s, temporalCharacter b E (F ((s+ch7Wavelength b (dot3 p v)) • v)) =
      temporalCharacter b E (F (s • v)) := by
  intro s
  rw [ch7_transfer_character b p E F hf, ch7_transfer_character b p E F hf,
    ch7_ray_spatial, ch7_ray_spatial]
  exact ch7_wavelength_period b _ (ne_of_gt hq) s

/-- 候補対応が全変位で成立する場合、周期集合そのものが一致する。 -/
theorem ch7_transfer_period_iff (b : ModelParameters) (p E v : Vec3)
    (F : Vec3 → Vec3) (hf : PhaseTransferGoal p E F) (L : ℝ) :
    (∀ s, temporalCharacter b E (F ((s+L) • v)) = temporalCharacter b E (F (s • v))) ↔
      Ch7RayPeriod b (dot3 p v) L := by
  unfold Ch7RayPeriod
  simp_rw [ch7_transfer_character b p E F hf, ch7_ray_spatial]

/-- 正準一形式の空間項と時間項は別の項である。
    位相の一致を一形式全体の値と混同すると二重計上になる。 -/
theorem ch7_graph_oneForm (z : PhasePoint) (F : Vec3 → Vec3)
    (hf : PhaseTransferGoal z.2.1 (temporalEnergy z) F) (dx : Vec3) :
    canonicalOneForm z ((dx,F dx),(0,0)) = 2 * dot3 z.2.1 dx := by
  rw [canonicalOneForm_energy_sign]
  change dot3 z.2.1 dx - dot3 (temporalEnergy z) (F dx) = 2*dot3 z.2.1 dx
  have h := hf dx
  linarith

/-! ## 7.7　有限量子状態上の候補並進と観測の限界 -/

def ch7ModeTranslate {I : Type} (b : ModelParameters) (E : I → Vec3)
    (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  temporalRotate b E (F dx) u

theorem ch7_mode_translation_law {I : Type} (b : ModelParameters) (E : I → Vec3)
    (F : Vec3 →ₗ[ℝ] Vec3) : Ch7TranslationLaw (ch7ModeTranslate b E F) := by
  constructor
  · intro u
    unfold ch7ModeTranslate
    rw [map_zero, ch4_rotate_zero]
  · intro x y u
    unfold ch7ModeTranslate
    rw [map_add, temporalRotate_compose]

theorem ch7_mode_weight {I : Type} [Fintype I] (b : ModelParameters) (E : I → Vec3)
    (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (u : TemporalAmplitude I) :
    totalWeight (ch7ModeTranslate b E F dx u) = totalWeight u :=
  temporalRotate_weight b E (F dx) u

theorem ch7_mode_support {Z I : Type} [Fintype Z] [Fintype I] (b : ModelParameters)
    (L : Ch2Labels Z I) (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3) (u : Ch2BlockAmplitude Z I)
    (hu : Ch2AmplitudePhysical (ch2Allowed b L) u) :
    Ch2AmplitudePhysical (ch2Allowed b L) (fun z => ch7ModeTranslate b L.energy F dx (u z)) :=
  ch2_temporalCharacter_physical b L (F dx) u hu

/-- 位相が空間変位に一致しても、第二章の直接古典位置読みは変化しない。
    位置干渉を得るには追加の物理的な読出し・相互作用が必要。 -/
theorem ch7_direct_read_still_blind {Z I : Type} [Fintype Z] [Fintype I]
    (b : ModelParameters) (E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3) (dx : Vec3)
    (ρ : Ch2HybridState Z I) (z : Z) :
    ch2SpatialProbability (ch2RephaseState (fun _ i => temporalCharacter b (E i) (F dx))
      (fun _ i => temporalCharacter_norm b (E i) (F dx)) ρ) z = ch2SpatialProbability ρ z :=
  ch2_rephaseState_spatial _ _ ρ z

/-- 周辺確率だけを入力にする任意の読みはこの位相操作に対して不変。
    時計が必ずこの種の関数だという仮定は置かない。 -/
theorem ch7_marginal_read_fixed {Z I : Type} [Fintype Z] [Fintype I]
    (read : (Z → ℝ) → ℝ) (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1) :
    Ch7KeepsRead (fun ρ : Ch2HybridState Z I => read (ch2SpatialProbability ρ))
      (ch2RephaseState s hs) := by
  intro ρ
  apply congrArg read
  funext z
  exact ch2_rephaseState_spatial s hs ρ z

/-- 内部の対角統計を含めた一般の読みも、位相のみの操作では変化しない。 -/
theorem ch7_joint_read_fixed {Z I : Type} [Fintype Z] [Fintype I]
    (read : (Z → I → ℝ) → ℝ) (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1) :
    Ch7KeepsRead (fun ρ : Ch2HybridState Z I => read (ch2JointProbability ρ))
      (ch2RephaseState s hs) := by
  intro ρ
  apply congrArg read
  funext z i
  exact ch2_rephaseState_joint s hs ρ z i

/-! ## 7.8　物理実装の未決仕様と限定的統合
仕様の成立を定義だけで保証しない。実際の変位操作、時計・位置読み、
物理制約、独立に測った運動量との位相対応が同じ模型で成立する必要がある。
-/

def Ch7PhysicalBridgeGoal {S I : Type} (b : ModelParameters)
    (clock : S → ℝ) (position : S → SpaceCoordinates) (physical : S → Prop)
    (actual : Vec3 → S → S) (p E : I → Vec3) (F : Vec3 →ₗ[ℝ] Vec3)
    (actualTemporalDelta : S → Vec3 → Vec3)
    (actualRelativePhase : S → Vec3 → I → I → ℂ) : Prop :=
  (∃ s, physical s) ∧ Ch7TranslationLaw actual ∧ Ch7FixedReadAction clock actual ∧
    Ch7PositionCovariant position actual ∧ (∀ dx s, physical s → physical (actual dx s)) ∧
    (∀ dx s, physical s → actualTemporalDelta s dx = F dx) ∧
    Ch7RelativeTransfer p E F ∧
    (∀ dx s i j, physical s → actualRelativePhase s dx i j =
      phase (temporalPhase b (E i) (F dx) - temporalPhase b (E j) (F dx)))

/-- 一つの非零横方向を持つモードでの構成可能性。
    単一の射影時計候補と線形 lift の代数的整合性。物理橋渡し仕様の証明ではない。 -/
theorem ch07_phase_certificate (b : ModelParameters) (n p E : Vec3)
    (hn : Ch6UnitDirection n) (hE : normSquared (ch6TransversePart n E) ≠ 0) :
    ∃ F : Vec3 →ₗ[ℝ] Vec3,
      Ch7FixedReadAction (fun z : PhasePoint => clockProjection n z.1.2) (ch7JointTranslate F) ∧
      Ch7TranslationLaw (ch7JointTranslate F) ∧
      Ch7PositionCovariant (fun z : PhasePoint => z.1.1) (ch7JointTranslate F) ∧
      (∀ dx, PreservesFreeShell b (ch7JointTranslate F dx)) ∧
      PhaseTransferGoal p E F ∧
      (∀ dx, temporalCharacter b E (F dx) = ch7SpatialCharacter b p dx) := by
  let F := ch7TransverseLift n p E
  have hc : ∀ dx, dot3 n (F dx) = 0 := ch7_transverse_lift_clock n p E hn
  have ht : PhaseTransferGoal p E F := ch7_transverse_lift_transfer n p E hn hE
  exact ⟨F, (ch7_projection_fixed_iff n F).mpr hc, ch7_translate_law F,
    ch7_translate_position F, ch7_translate_preserves_shell b F, ht,
    ch7_transfer_character b p E F ht⟩

/-! ## 7.9　公理依存監査
以下はコンパイル後の検査用。物理入力は定義・引数にも含まれる。
-/

#print axioms ch7_read_compose
#print axioms ch7_read_inverse
#print axioms ch7_translate_law
#print axioms ch7_translate_preserves_shell
#print axioms ch7_translate_oneForm
#print axioms ch7_translate_twoForm_difference
#print axioms ch7_projection_fixed_iff
#print axioms ch7_phase_match_iff
#print axioms ch7_transverse_energy_dot
#print axioms ch7_transverse_lift_clock
#print axioms ch7_transverse_lift_transfer
#print axioms ch7_aligned_no_transfer
#print axioms ch7_lift_freedom
#print axioms ch7_common_implies_relative
#print axioms ch7_relative_anchor_iff
#print axioms ch7_relative_and_anchor_common
#print axioms ch7_relative_matrix_transfer
#print axioms ch7_same_momentum_relative_trivial
#print axioms ch7_two_mode_relative_lift
#print axioms ch7_relative_nontrivial_entry
#print axioms ch7_relative_injective
#print axioms ch7_three_direction_obstruction
#print axioms ch7_reference_separates
#print axioms ch7_ray_period_iff
#print axioms ch7_wavelength_period
#print axioms ch7_wavelength_minimal
#print axioms ch7_momentum_wavelength
#print axioms ch7_transferred_wavelength
#print axioms ch7_transfer_period_iff
#print axioms ch7_graph_oneForm
#print axioms ch7_mode_translation_law
#print axioms ch7_mode_support
#print axioms ch7_direct_read_still_blind
#print axioms ch7_marginal_read_fixed
#print axioms ch7_joint_read_fixed
#print axioms ch07_phase_certificate

end TemporalReconstruction
