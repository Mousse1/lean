module

public import Mathlib

/-!
第一章　基礎定義・物理的仮定・証明範囲
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

/-!
# 第一部　基礎仮定と数学的限界
# 第一章　基礎定義・物理的仮定・証明範囲
## 十二次元拡張相空間における量子力学の幾何学的再構成

想定環境：Lean 4.24.0 / mathlib v4.24.0。
独立した名前空間 TemporalReconstruction を使用する。
実コンパイル未確認。後続章はこのファイルの定義を継承する。

### 基礎仮定（物理的入力）

F1. 空間的座標 x と時間的物理量 T は局所的に各三成分を持つ。
    時間的物理量の中に観測される一次元の時間が含まれるという仮説を検証する。
    ここでは T の全成分が独立した物理時計であるとは仮定しない。
F2. 共役量 p, P を持つ正準座標表示 z=((x,T),(p,P)) を採用する。
    正準1形式 θ=p·dx+P·dT、正準2形式 Ω=-dθ の座標式を与える。
    P=-E を符号規約とする。c>0、ℏ>0、μ≥0（μ はエネルギー単位）。
F3. 自由質量殻 |E|²=c²|p|²+μ² を物理的制約として採用する。
    三成分の存在だけから質量殻や計量符号は従わない。
    相互作用中の制約、実際の保存量・発展生成子は後続章で検証する。
F4. 時間的自由度に限り、有限直交モードの複素振幅・線形重ね合わせ・
    正定値の ℓ² 内積および Born 則を入力として認める。
    係数の添字は時間側のモードを表す。空間位置・空間運動量を
    重ね合わせるための基底として別途導入することはしない。

### 構成仮定の候補（基礎仮定には固定しない）

時間的構造の周期性・コンパクト性・離散性、計量の大域的構造、
時間的並進と共役量との量子的対応、時計の選択、空間との結合則。
本章の temporalCharacter は時間的位相規約の候補であり、物理的な
並進生成子との同定や量子化の導出は第四章以降の課題とする。
有限モデルは連続12次元相空間そのものではなく、対応は別途必要。

### 創発仮説・検証命題（未証明の目標）

H3. 全保存量・相互作用・量子的相関・統計的方向性から古典時計を抽出する。
H4. 空間的波動性を独立に仮定せず、時間側の量子性から空間的干渉・
    非両立な位置運動量測定を構成できるかを調べる。
H5. 同一の非自明な模型（または整合する極限系列）から指定範囲の
    量子力学を再現する。これらを本章の仮定として採用しない。

### 本章では採用しない仮定

空間波動関数、空間平面波、空間的な量子正準交換関係、外部古典時間、
Schrödinger 方程式、ド・ブロイ関係、時計方向の固定、物理的収縮の機構。
Born 則は入力なので、その起源を説明したとは主張しない。
古典的な Poisson 括弧と量子的な交換子は別の構造である。

### 本章の証明範囲

局所的な実12次元の線形正準モデル、正準形式の交代性・双線形性・
非退化性、線形観測量の正準Poisson関係、自由質量殻の代数的性質、
時間側の有限量子状態の規格化・正性、時間的位相候補の代数的性質。
一般多様体の微分形式・Jacobi恒等式・大域的シンプレクティック構造、
連続量子化、相互作用、時計、空間的量子性の創発は未証明。

後続章の目標は Prop または明示的な候補条件として管理する。
未証明の物理命題を公理として追加しない。

実行：lake env lean ReconstructionChapter01_Foundations.lean
-/

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 1.1　十二次元正準座標と基本演算 -/

abbrev SpatialIndex := Fin 3
abbrev TemporalIndex := Fin 3
abbrev Vec3 := Fin 3 → ℝ
abbrev SpaceCoordinates := SpatialIndex → ℝ
abbrev TimeCoordinates := TemporalIndex → ℝ
abbrev SpatialMomenta := SpatialIndex → ℝ
abbrev TemporalMomenta := TemporalIndex → ℝ
abbrev EnergyVector := TemporalIndex → ℝ

/-- 局所モデルの座標順：((x,T),(p,P))。 -/
abbrev PhasePoint := (SpaceCoordinates × TimeCoordinates) ×
  (SpatialMomenta × TemporalMomenta)

theorem phasePoint_finrank : Module.finrank ℝ PhasePoint = 12 := by
  simp [PhasePoint, SpaceCoordinates, TimeCoordinates, SpatialMomenta,
    TemporalMomenta, SpatialIndex, TemporalIndex]

def vec3 (a b c : ℝ) : Vec3 := ![a, b, c]

def dot3 (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def normSquared (u : Vec3) : ℝ := dot3 u u

theorem dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  unfold dot3
  ring

@[simp] theorem dot3_zero_left (v : Vec3) : dot3 0 v = 0 := by
  simp [dot3]

@[simp] theorem dot3_zero_right (u : Vec3) : dot3 u 0 = 0 := by
  simp [dot3]

theorem dot3_add_left (u v w : Vec3) :
    dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp [dot3, Pi.add_apply] <;> ring

theorem dot3_add_right (u v w : Vec3) :
    dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp [dot3, Pi.add_apply] <;> ring

theorem dot3_smul_left (a : ℝ) (u v : Vec3) :
    dot3 (a • u) v = a * dot3 u v := by
  simp [dot3, Pi.smul_apply, smul_eq_mul] <;> ring

theorem dot3_smul_right (a : ℝ) (u v : Vec3) :
    dot3 u (a • v) = a * dot3 u v := by
  simp [dot3, Pi.smul_apply, smul_eq_mul] <;> ring

theorem dot3_neg_right (u v : Vec3) : dot3 u (-v) = -dot3 u v := by
  simp [dot3] <;> ring

theorem normSquared_nonneg (u : Vec3) : 0 ≤ normSquared u := by
  unfold normSquared dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem dot3_self_eq_zero (u : Vec3) (h : dot3 u u = 0) : u = 0 := by
  have h0 : u 0 = 0 := by
    by_contra hn
    have hp : 0 < (u 0)^2 := sq_pos_of_ne_zero hn
    unfold dot3 at h
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by
    by_contra hn
    have hp : 0 < (u 1)^2 := sq_pos_of_ne_zero hn
    unfold dot3 at h
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by
    by_contra hn
    have hp : 0 < (u 2)^2 := sq_pos_of_ne_zero hn
    unfold dot3 at h
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  funext i
  fin_cases i <;> assumption

/-- P=-E は規約であり、観測エネルギーの選択ではない。 -/
def temporalEnergy (z : PhasePoint) : EnergyVector := fun a => -z.2.2 a

theorem temporalMomentum_eq_neg_energy (z : PhasePoint) (a : TemporalIndex) :
    z.2.2 a = -temporalEnergy z a := by
  simp [temporalEnergy]

/-! ## 1.2　正準1形式と正準2形式の座標表現

接ベクトルを同じ実ベクトル空間の元として表す。
定数係数の2形式を扱う。微分形式ライブラリ上で dΩ=0 を証明したものではない。
-/

def canonicalOneForm (z v : PhasePoint) : ℝ :=
  dot3 z.2.1 v.1.1 + dot3 z.2.2 v.1.2

theorem canonicalOneForm_energy_sign (z v : PhasePoint) :
    canonicalOneForm z v = dot3 z.2.1 v.1.1 - dot3 (temporalEnergy z) v.1.2 := by
  unfold canonicalOneForm temporalEnergy dot3
  ring

/-- Ω=Σ dxᵢ∧dpᵢ + Σ dTₐ∧dPₐ の座標式。 -/
def canonicalTwoForm (u v : PhasePoint) : ℝ :=
  dot3 u.1.1 v.2.1 - dot3 v.1.1 u.2.1 +
  (dot3 u.1.2 v.2.2 - dot3 v.1.2 u.2.2)

theorem canonicalTwoForm_alternating (u : PhasePoint) :
    canonicalTwoForm u u = 0 := by
  simp [canonicalTwoForm]

theorem canonicalTwoForm_skew (u v : PhasePoint) :
    canonicalTwoForm u v = -canonicalTwoForm v u := by
  unfold canonicalTwoForm
  ring

theorem canonicalTwoForm_add_left (u v w : PhasePoint) :
    canonicalTwoForm (u + v) w = canonicalTwoForm u w + canonicalTwoForm v w := by
  change dot3 (u.1.1 + v.1.1) w.2.1 - dot3 w.1.1 (u.2.1 + v.2.1) +
      (dot3 (u.1.2 + v.1.2) w.2.2 - dot3 w.1.2 (u.2.2 + v.2.2)) = _
  simp only [dot3_add_left, dot3_add_right, canonicalTwoForm]
  ring

theorem canonicalTwoForm_add_right (u v w : PhasePoint) :
    canonicalTwoForm u (v + w) = canonicalTwoForm u v + canonicalTwoForm u w := by
  rw [canonicalTwoForm_skew u (v + w), canonicalTwoForm_add_left,
    canonicalTwoForm_skew v u, canonicalTwoForm_skew w u]
  ring

theorem canonicalTwoForm_smul_left (a : ℝ) (u v : PhasePoint) :
    canonicalTwoForm (a • u) v = a * canonicalTwoForm u v := by
  change dot3 (a • u.1.1) v.2.1 - dot3 v.1.1 (a • u.2.1) +
    (dot3 (a • u.1.2) v.2.2 - dot3 v.1.2 (a • u.2.2)) = _
  simp only [dot3_smul_left, dot3_smul_right, canonicalTwoForm]
  ring

theorem canonicalTwoForm_smul_right (a : ℝ) (u v : PhasePoint) :
    canonicalTwoForm u (a • v) = a * canonicalTwoForm u v := by
  rw [canonicalTwoForm_skew u (a • v), canonicalTwoForm_smul_left,
    canonicalTwoForm_skew v u]
  ring

/-- 左核が零であること。双線形性・交代性と併せて局所モデルの非退化性を保証。 -/
theorem canonicalTwoForm_nondegenerate (u : PhasePoint)
    (h : ∀ v : PhasePoint, canonicalTwoForm u v = 0) : u = 0 := by
  rcases u with ⟨⟨x, T⟩, ⟨p, P⟩⟩
  have hx : dot3 x x = 0 := by
    simpa [canonicalTwoForm] using h ((0, 0), (x, 0))
  have hT : dot3 T T = 0 := by
    simpa [canonicalTwoForm] using h ((0, 0), (0, T))
  have hp : -dot3 p p = 0 := by
    simpa [canonicalTwoForm] using h ((p, 0), (0, 0))
  have hP : -dot3 P P = 0 := by
    simpa [canonicalTwoForm] using h ((0, P), (0, 0))
  have hx0 := dot3_self_eq_zero x hx
  have hT0 := dot3_self_eq_zero T hT
  have hp0 := dot3_self_eq_zero p (by linarith [hp])
  have hP0 := dot3_self_eq_zero P (by linarith [hP])
  simp [hx0, hT0, hp0, hP0]

/-! ## 1.3　線形観測量の古典Poisson関係

線形観測量 f の係数 (∂x f,∂T f,∂p f,∂P f) を PhasePoint と同じ型で表す。
この座標式は線形観測量の括弧であり、一般滑らかな関数のPoisson代数や
量子的交換関係を導出するものではない。
-/

def linearPoisson (f g : PhasePoint) : ℝ := canonicalTwoForm f g

def axis (i : Fin 3) : Vec3 := fun j => if j = i then 1 else 0

theorem dot3_axis (i j : Fin 3) : dot3 (axis i) (axis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [axis, dot3]

def xCoeff (i : SpatialIndex) : PhasePoint := ((axis i, 0), (0, 0))
def tCoeff (a : TemporalIndex) : PhasePoint := ((0, axis a), (0, 0))
def pCoeff (i : SpatialIndex) : PhasePoint := ((0, 0), (axis i, 0))
def PCoeff (a : TemporalIndex) : PhasePoint := ((0, 0), (0, axis a))
def ECoeff (a : TemporalIndex) : PhasePoint := ((0, 0), (0, -axis a))

theorem poisson_x_p (i j : SpatialIndex) :
    linearPoisson (xCoeff i) (pCoeff j) = if i = j then 1 else 0 := by
  simp [linearPoisson, canonicalTwoForm, xCoeff, pCoeff, dot3_axis]

theorem poisson_t_P (a b : TemporalIndex) :
    linearPoisson (tCoeff a) (PCoeff b) = if a = b then 1 else 0 := by
  simp [linearPoisson, canonicalTwoForm, tCoeff, PCoeff, dot3_axis]

theorem poisson_t_E (a b : TemporalIndex) :
    linearPoisson (tCoeff a) (ECoeff b) = -(if a = b then 1 else 0) := by
  simp [linearPoisson, canonicalTwoForm, tCoeff, ECoeff, dot3_neg_right, dot3_axis]

theorem poisson_spatial_commuting_coordinates (i j : SpatialIndex) :
    linearPoisson (xCoeff i) (xCoeff j) = 0 ∧
    linearPoisson (pCoeff i) (pCoeff j) = 0 := by
  constructor <;> simp [linearPoisson, canonicalTwoForm, xCoeff, pCoeff]

theorem poisson_temporal_commuting_coordinates (a b : TemporalIndex) :
    linearPoisson (tCoeff a) (tCoeff b) = 0 ∧
    linearPoisson (PCoeff a) (PCoeff b) = 0 := by
  constructor <;> simp [linearPoisson, canonicalTwoForm, tCoeff, PCoeff]

theorem poisson_cross_sectors (i : SpatialIndex) (a : TemporalIndex) :
    linearPoisson (xCoeff i) (tCoeff a) = 0 ∧
    linearPoisson (xCoeff i) (PCoeff a) = 0 ∧
    linearPoisson (pCoeff i) (tCoeff a) = 0 ∧
    linearPoisson (pCoeff i) (PCoeff a) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [linearPoisson, canonicalTwoForm, xCoeff, pCoeff, tCoeff, PCoeff]

/-! ## 1.4　自由質量殻とエネルギー候補 -/

structure ModelParameters where
  lightSpeed : ℝ
  hbar : ℝ
  massParameter : ℝ
  lightSpeed_pos : 0 < lightSpeed
  hbar_pos : 0 < hbar
  massParameter_nonneg : 0 ≤ massParameter

def energyMagnitude (E : EnergyVector) : ℝ := Real.sqrt (normSquared E)

theorem energyMagnitude_nonneg (E : EnergyVector) : 0 ≤ energyMagnitude E :=
  Real.sqrt_nonneg _

theorem energyMagnitude_sq (E : EnergyVector) :
    energyMagnitude E ^ 2 = normSquared E :=
  Real.sq_sqrt (normSquared_nonneg E)

/-- ここでの質量殻は自由チャネルのもの。 -/
def freeMassConstraint (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector) : ℝ :=
  (b.lightSpeed ^ 2 * normSquared p + b.massParameter ^ 2 - normSquared E) / 2

def onFreeMassShell (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector) : Prop :=
  freeMassConstraint b p E = 0

theorem freeMassShell_iff (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector) :
    onFreeMassShell b p E ↔
      normSquared E = b.lightSpeed ^ 2 * normSquared p + b.massParameter ^ 2 := by
  unfold onFreeMassShell freeMassConstraint
  constructor <;> intro h <;> linarith

def phasePointOnShell (b : ModelParameters) (z : PhasePoint) : Prop :=
  onFreeMassShell b z.2.1 (temporalEnergy z)

theorem shell_energy_magnitude (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector)
    (hs : onFreeMassShell b p E) :
    energyMagnitude E = Real.sqrt (b.lightSpeed ^ 2 * normSquared p + b.massParameter ^ 2) := by
  unfold energyMagnitude
  rw [(freeMassShell_iff b p E).mp hs]

theorem shell_energy_squared_pos (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector)
    (hm : b.massParameter ≠ 0) (hs : onFreeMassShell b p E) : 0 < normSquared E := by
  rw [(freeMassShell_iff b p E).mp hs]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg b.lightSpeed) (normSquared_nonneg p)) (sq_pos_of_ne_zero hm)

/-- どの空間運動量にも自由質量殻の解が存在する。時計の選択ではない。 -/
theorem freeMassShell_exists (b : ModelParameters) (p : SpatialMomenta) :
    ∃ E : EnergyVector, onFreeMassShell b p E := by
  let s : ℝ := b.lightSpeed ^ 2 * normSquared p + b.massParameter ^ 2
  have hs : 0 ≤ s := add_nonneg
    (mul_nonneg (sq_nonneg b.lightSpeed) (normSquared_nonneg p)) (sq_nonneg b.massParameter)
  refine ⟨vec3 (Real.sqrt s) 0 0, (freeMassShell_iff b p _).mpr ?_⟩
  change normSquared (vec3 (Real.sqrt s) 0 0) = s
  have hsq := Real.sq_sqrt hs
  norm_num [normSquared, dot3, vec3] <;> nlinarith [hsq]

theorem shell_energy_sign_symmetry (b : ModelParameters) (p : SpatialMomenta) (E : EnergyVector)
    (hs : onFreeMassShell b p E) : onFreeMassShell b p (-E) := by
  have h := (freeMassShell_iff b p E).mp hs
  apply (freeMassShell_iff b p (-E)).mpr
  have he : normSquared (-E) = normSquared E := by
    simp [normSquared, dot3] <;> ring
  rw [he, h]

/-- 時計とエネルギーの射影候補。n の選択は基礎仮定には含めない。 -/
def clockProjection (n T : Vec3) : ℝ := dot3 n T

def energyProjection (n E : Vec3) : ℝ := dot3 n E

/-- ノルムの非負性は、実際の発展生成子の正エネルギー性を保証しない。 -/
def PositiveEnergyBranch (read : EnergyVector → ℝ) (E : EnergyVector) : Prop := 0 < read E

/-! ## 1.5　時間側の有限量子状態とBorn則

時間側のみに有限直交モード I を与える。ℂ の線形構造・ℓ²内積・Born則は
物理的入力 F4 であり、三次元性からの導出結果ではない。
有限モード数と時間座標の次元数3を混同しない。
係数関数型の既定ノルムを ℓ² ノルムと同一視しない。
-/

abbrev TemporalAmplitude (I : Type) := I → ℂ
abbrev TemporalHilbert (I : Type) [Fintype I] := EuclideanSpace ℂ I

def temporalInner {I : Type} [Fintype I] (u v : TemporalAmplitude I) : ℂ :=
  ∑ i, star (u i) * v i

def temporalSuperpose {I : Type} (a b : ℂ) (u v : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => a * u i + b * v i

def bornWeight {I : Type} (u : TemporalAmplitude I) (i : I) : ℝ := ‖u i‖ ^ 2

def totalWeight {I : Type} [Fintype I] (u : TemporalAmplitude I) : ℝ := ∑ i, bornWeight u i

def IsNormalized {I : Type} [Fintype I] (u : TemporalAmplitude I) : Prop := totalWeight u = 1

/-- 規格化状態は線形空間ではない。線形結合後の規格化は別途要求する。 -/
def TemporalState (I : Type) [Fintype I] := {u : TemporalAmplitude I // IsNormalized u}

def bornProbability {I : Type} [Fintype I] (u : TemporalState I) (i : I) : ℝ :=
  bornWeight u.val i

theorem bornWeight_nonneg {I : Type} (u : TemporalAmplitude I) (i : I) :
    0 ≤ bornWeight u i := sq_nonneg _

theorem totalWeight_nonneg {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    0 ≤ totalWeight u := by
  unfold totalWeight
  exact Finset.sum_nonneg (fun i _ => bornWeight_nonneg u i)

theorem bornWeight_le_total {I : Type} [Fintype I] (u : TemporalAmplitude I) (i : I) :
    bornWeight u i ≤ totalWeight u := by
  classical
  unfold totalWeight
  exact Finset.single_le_sum (fun j _ => bornWeight_nonneg u j) (Finset.mem_univ i)

theorem totalWeight_eq_zero_iff {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    totalWeight u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi := bornWeight_le_total u i
    rw [h] at hi
    change u i = 0
    by_contra hn
    have hp : 0 < ‖u i‖ := norm_pos_iff.mpr hn
    have hw : 0 < bornWeight u i := by
      unfold bornWeight
      nlinarith [mul_pos hp hp]
    exact (not_lt_of_ge hi) hw
  · intro h
    subst u
    simp [totalWeight, bornWeight]

theorem temporalInner_self {I : Type} [Fintype I]
    (u : TemporalAmplitude I) :
    temporalInner u u = (totalWeight u : ℂ) := by
  unfold temporalInner totalWeight bornWeight
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.star_def]
  exact Complex.normSq_eq_conj_mul_self.symm

theorem bornProbability_bounds {I : Type} [Fintype I] (u : TemporalState I) (i : I) :
    0 ≤ bornProbability u i ∧ bornProbability u i ≤ 1 := by
  refine ⟨bornWeight_nonneg u.val i, ?_⟩
  have h := bornWeight_le_total u.val i
  have hn : totalWeight u.val = 1 := u.property
  rw [hn] at h
  exact h

theorem bornProbability_sum {I : Type} [Fintype I] (u : TemporalState I) :
    (∑ i, bornProbability u i) = 1 := u.property

def basisAmplitude {I : Type} (i : I) : TemporalAmplitude I := by
  classical
  exact fun j => if j = i then 1 else 0

theorem basisAmplitude_normalized {I : Type} [Fintype I] (i : I) :
    IsNormalized (basisAmplitude i) := by
  classical
  unfold IsNormalized totalWeight
  calc
    (∑ j : I, bornWeight (basisAmplitude i) j) =
        ∑ j : I, (if j = i then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [bornWeight, basisAmplitude, h]
    _ = 1 := by simp

def basisState {I : Type} [Fintype I] (i : I) : TemporalState I :=
  ⟨basisAmplitude i, basisAmplitude_normalized i⟩

theorem temporalState_exists {I : Type} [Fintype I] [Nonempty I] : Nonempty (TemporalState I) := by
  let i : I := Classical.choice (inferInstance : Nonempty I)
  exact ⟨basisState i⟩

/-! ## 1.6　時間的並進の位相候補（第四章における検証の準備）

候補の位相 φ=-E·ΔT/ℏ とその複素指標。ここでは物理的な時間発展を
仮定しない。空間座標に依存する位相、古典時計、空間並進は入力しない。
実数の変位は局所的な座標変位である。周期模型への降下条件は後続章。
-/

def phase (s : ℝ) : ℂ := Complex.exp (Complex.I * (s : ℂ))

theorem phase_norm (s : ℝ) : ‖phase s‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  push_cast
  rw [mul_add, Complex.exp_add]

def temporalPhase (b : ModelParameters) (E dT : Vec3) : ℝ := -dot3 E dT / b.hbar

def temporalCharacter (b : ModelParameters) (E dT : Vec3) : ℂ :=
  phase (temporalPhase b E dT)

theorem temporalPhase_add (b : ModelParameters) (E u v : Vec3) :
    temporalPhase b E (u + v) = temporalPhase b E u + temporalPhase b E v := by
  simp only [temporalPhase, dot3_add_right, neg_add, add_div]

theorem temporalCharacter_zero (b : ModelParameters) (E : Vec3) :
    temporalCharacter b E 0 = 1 := by
  simp [temporalCharacter, temporalPhase, phase]

theorem temporalCharacter_add (b : ModelParameters) (E u v : Vec3) :
    temporalCharacter b E (u + v) = temporalCharacter b E u * temporalCharacter b E v := by
  unfold temporalCharacter
  rw [temporalPhase_add, phase_add]

theorem temporalCharacter_norm (b : ModelParameters) (E dT : Vec3) :
    ‖temporalCharacter b E dT‖ = 1 := phase_norm _

/-- E は時間モードの候補共役量。幾何学的な並進生成子との同定は未証明。 -/
def temporalRotate {I : Type} (b : ModelParameters) (E : I → EnergyVector)
    (dT : Vec3) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => temporalCharacter b (E i) dT * u i

theorem temporalRotate_weight {I : Type} [Fintype I] (b : ModelParameters)
    (E : I → EnergyVector) (dT : Vec3) (u : TemporalAmplitude I) :
    totalWeight (temporalRotate b E dT u) = totalWeight u := by
  unfold totalWeight
  apply Finset.sum_congr rfl
  intro i _
  simp [bornWeight, temporalRotate, norm_mul, temporalCharacter_norm]

theorem temporalRotate_compose {I : Type} (b : ModelParameters) (E : I → EnergyVector)
    (s t : Vec3) (u : TemporalAmplitude I) :
    temporalRotate b E (s + t) u = temporalRotate b E s (temporalRotate b E t u) := by
  funext i
  simp [temporalRotate, temporalCharacter_add, mul_assoc]

/-! ## 1.7　後続章の未決の仕様（A01・A02の一部）

次の定義は判定基準であり、物理法則としての成立を仮定しない。
特に単なる代数的存在・位相一致は、時計や並進の物理的同定ではない。
-/

/-- 時計候補の較正・順序等は第六章で別途強化する。 -/
abbrev ClockCandidate := PhasePoint → ℝ

/-- 観測エネルギー候補。実際の保存量・発展生成子との対応は未決。 -/
abbrev EnergyCandidate := PhasePoint → ℝ

/-- 指定した物理的な変換が、指定した古典時計候補の読みを保つか。 -/
def PreservesClock (clock : ClockCandidate) (F : PhasePoint → PhasePoint) : Prop :=
  ∀ z, clock (F z) = clock z

/-- 共通の変換が自由質量殻を保つという条件。成立は後続章で検証する。 -/
def PreservesFreeShell (b : ModelParameters) (F : PhasePoint → PhasePoint) : Prop :=
  ∀ z, phasePointOnShell b z → phasePointOnShell b (F z)

/-- 指定した時間的位相候補と、後に独立に構成する空間並進との対応仕様。
    ここでは物理的な lift の存在や一意性を主張しない。 -/
def PhaseTransferGoal (p E : Vec3) (lift : Vec3 → Vec3) : Prop :=
  ∀ dx, -dot3 E (lift dx) = dot3 p dx

/-! ## 1.8　本章の統合結果

局所線形正準モデルと有限時間量子状態が個別に非自明に構成可能であること。
両者の力学的接続、実際の時計、物理的な位置観測は証明範囲外。
-/

theorem ch01_foundation_certificate (b : ModelParameters) (I : Type) [Fintype I] [Nonempty I] :
    Module.finrank ℝ PhasePoint = 12 ∧
    (∀ u : PhasePoint, canonicalTwoForm u u = 0) ∧
    (∀ u : PhasePoint, (∀ v : PhasePoint, canonicalTwoForm u v = 0) → u = 0) ∧
    (∀ p : SpatialMomenta, ∃ E : EnergyVector, onFreeMassShell b p E) ∧
    Nonempty (TemporalState I) := by
  exact ⟨phasePoint_finrank, canonicalTwoForm_alternating,
    canonicalTwoForm_nondegenerate, freeMassShell_exists b, temporalState_exists⟩

/-! ## 1.9　公理依存監査

次の命令は Lean 実行時に表示するためのものであり、監査の実行結果ではない。
Mathlibの推移的依存、定理引数の物理仮定、定義に埋め込まれた条件を区別する。
独自の公理宣言・未証明の証明穴は使用しない。
-/

#print axioms phasePoint_finrank
#print axioms canonicalOneForm_energy_sign
#print axioms canonicalTwoForm_add_left
#print axioms canonicalTwoForm_smul_left
#print axioms canonicalTwoForm_nondegenerate
#print axioms poisson_x_p
#print axioms poisson_t_P
#print axioms poisson_t_E
#print axioms poisson_cross_sectors
#print axioms freeMassShell_iff
#print axioms freeMassShell_exists
#print axioms shell_energy_sign_symmetry
#print axioms totalWeight_eq_zero_iff
#print axioms temporalInner_self
#print axioms bornProbability_sum
#print axioms bornProbability_bounds
#print axioms temporalState_exists
#print axioms temporalCharacter_add
#print axioms temporalRotate_weight
#print axioms temporalRotate_compose
#print axioms ch01_foundation_certificate

end TemporalReconstruction
