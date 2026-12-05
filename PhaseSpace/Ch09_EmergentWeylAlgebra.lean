module

public import PhaseSpace.Ch08_SpatialInterference

/-!
# 第三部　時間的構造からの空間的量子性の導出
# 第九章　空間的非可換性と実効的な正準観測代数
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第一〜第八章の定義・定理を継承する。

### 本章の構成条件と証明範囲
J1. 時間側の有限振幅空間に作用する演算子を比較する。空間の波動関数、
    空間 CCR、実際の位置・運動量演算子は基礎仮定に加えない。
J2. 第八章の二結果干渉読出しと時間モードの直接読出しを鋭い測定候補とする。
    正の共同効果による同時再現の可否を全入力について検査する。
J3. 第四章の巡回シフトと位相乗算を実効 Weyl 対の候補とする。
    物理的位置・運動量・変位の較正は別条件。有限周期格子の添字を
    無条件に空間座標と同一視しない。
J4. 質量殻支持、全保存量、時計の読みは別々に検査する。
    時計を特定座標成分に固定しない。時計記録・対角統計など任意の
    実数値読みを扱う。対象単独の共役量を保存しない測定は装置との
    共役量交換を必要とし得るが、その実装はここで証明しない。

二モードの非可換性・測定の非両立性、線形な有限 Weyl 関係と確率共変性、
三方向の容量制約、制約支持と保存量の整合条件を扱う。
古典空間の直接観測量は依然可換である。量子時間側の非可換演算子と
位置・運動量の物理同定、連続極限、一般の不確定性原理は別の課題である。
特に、二値の候補読出しを実空間に較正したことや、全ての構成条件を
同一の物理模型で同時に実現したことを本章の定理と混同してはならない。

実行：lake build +PhaseSpace.Ch09_EmergentWeylAlgebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 9.1　時間側の二つの観測代数
Z: モードを区別する符号作用。X: 二モードの交換作用。
名前は Pauli 型の代数を示し、実空間の位置・運動量とは未同定。 -/

def ch9Z (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then u 0 else -u 1

def ch9X (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then u 1 else u 0

theorem ch9_z_involution (u : TemporalAmplitude (Fin 2)) : ch9Z (ch9Z u) = u := by
  funext i
  fin_cases i <;> norm_num [ch9Z]

theorem ch9_x_involution (u : TemporalAmplitude (Fin 2)) : ch9X (ch9X u) = u := by
  funext i
  fin_cases i <;> norm_num [ch9X]

theorem ch9_z_inner : Ch5InnerPreserving ch9Z := by
  intro u v
  norm_num [temporalInner, Fin.sum_univ_two, ch9Z, star_neg] <;> ring

theorem ch9_x_inner : Ch5InnerPreserving ch9X := by
  intro u v
  norm_num [temporalInner, Fin.sum_univ_two, ch9X] <;> ring

theorem ch9_z_weight (u : TemporalAmplitude (Fin 2)) : totalWeight (ch9Z u) = totalWeight u :=
  ch5_innerPreserving_weight ch9Z ch9_z_inner u

theorem ch9_x_weight (u : TemporalAmplitude (Fin 2)) : totalWeight (ch9X u) = totalWeight u :=
  ch5_innerPreserving_weight ch9X ch9_x_inner u

theorem ch9_anticommute (u : TemporalAmplitude (Fin 2)) :
    ch9Z (ch9X u) = fun i => -ch9X (ch9Z u) i := by
  funext i
  fin_cases i <;> norm_num [ch9Z, ch9X]

theorem ch9_noncommute : ∃ u : TemporalAmplitude (Fin 2), ch9Z (ch9X u) ≠ ch9X (ch9Z u) := by
  refine ⟨ch5Input, ?_⟩
  intro h
  have he := congrFun h (1 : Fin 2)
  norm_num [ch9X, ch9Z, ch5Input] at he

/-- モード観測の二つの射影。 -/
def ch9ModeProject (a : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    TemporalAmplitude (Fin 2) := fun i => if i = a then u i else 0

/-- 干渉観測の二つの射影（X の ±1 固有空間）。 -/
def ch9FringeProject (a : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    TemporalAmplitude (Fin 2) := fun i =>
  if a = 0 then (u 0+u 1)/2 else if i = 0 then (u 0-u 1)/2 else -((u 0-u 1)/2)

theorem ch9_mode_project_idempotent (a : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch9ModeProject a (ch9ModeProject a u) = ch9ModeProject a u := by
  funext i
  by_cases h : i = a <;> simp [ch9ModeProject, h]

theorem ch9_fringe_project_idempotent (a : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    ch9FringeProject a (ch9FringeProject a u) = ch9FringeProject a u := by
  funext i
  fin_cases a <;> fin_cases i <;> norm_num [ch9FringeProject] <;> ring

theorem ch9_mode_project_complete (u : TemporalAmplitude (Fin 2)) (i : Fin 2) :
    ch9ModeProject 0 u i + ch9ModeProject 1 u i = u i := by
  fin_cases i <;> norm_num [ch9ModeProject]

theorem ch9_fringe_project_complete (u : TemporalAmplitude (Fin 2)) (i : Fin 2) :
    ch9FringeProject 0 u i + ch9FringeProject 1 u i = u i := by
  fin_cases i <;> norm_num [ch9FringeProject] <;> ring

theorem ch9_mode_project_orthogonal (u v : TemporalAmplitude (Fin 2)) :
    temporalInner (ch9ModeProject 0 u) (ch9ModeProject 1 v) = 0 := by
  norm_num [temporalInner, Fin.sum_univ_two, ch9ModeProject]

theorem ch9_fringe_project_orthogonal (u v : TemporalAmplitude (Fin 2)) :
    temporalInner (ch9FringeProject 0 u) (ch9FringeProject 1 v) = 0 := by
  norm_num [temporalInner, Fin.sum_univ_two, ch9FringeProject, star_neg] <;> ring

theorem ch9_mode_project_probability (a : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    totalWeight (ch9ModeProject a u) = bornWeight u a := by
  fin_cases a <;> norm_num [totalWeight, bornWeight, Fin.sum_univ_two, ch9ModeProject]

/-- 第八章の干渉確率は射影後の重みでもある。 -/
theorem ch9_fringe_project_probability (a : Fin 2) (u : TemporalAmplitude (Fin 2)) :
    totalWeight (ch9FringeProject a u) = ch8PortWeight (ch2Outer u) a := by
  rw [ch8PortWeight, ch8_effect_pure]
  fin_cases a <;>
    norm_num [totalWeight, bornWeight, Fin.sum_univ_two, ch9FringeProject,
      temporalInner, ch6BinaryKet, norm_div, norm_neg] <;> ring

/-- 交換操作はモード確率を交換し、符号作用はモード確率を保存する。 -/
theorem ch9_x_mode_swap (u : TemporalAmplitude (Fin 2)) :
    bornWeight (ch9X u) 0 = bornWeight u 1 ∧
    bornWeight (ch9X u) 1 = bornWeight u 0 := by
  constructor <;> norm_num [bornWeight, ch9X]

theorem ch9_z_mode_fixed (u : TemporalAmplitude (Fin 2)) (i : Fin 2) :
    bornWeight (ch9Z u) i = bornWeight u i := by
  fin_cases i <;> norm_num [bornWeight, ch9Z, norm_neg]

/-- Z の符号反転は第八章の二つの干渉読出しを交換する。 -/
theorem ch9_z_port_swap (u : TemporalAmplitude (Fin 2)) :
    ch8PortWeight (ch2Outer (ch9Z u)) 0 = ch8PortWeight (ch2Outer u) 1 ∧
    ch8PortWeight (ch2Outer (ch9Z u)) 1 = ch8PortWeight (ch2Outer u) 0 := by
  constructor
  · rw [ch8_port_zero, ch8_port_one]
    norm_num [ch8DiagonalPart, ch8InterferencePart, ch2Outer, ch9Z, star_neg,
      Complex.neg_re] <;> ring
  · rw [ch8_port_one, ch8_port_zero]
    norm_num [ch8DiagonalPart, ch8InterferencePart, ch2Outer, ch9Z, star_neg,
      Complex.neg_re] <;> ring

/-- Z と X の符号観測を、実数の二値に較正する候補。 -/
def ch9AffineObservable (A : TemporalAmplitude (Fin 2) → TemporalAmplitude (Fin 2))
    (center scale : ℝ) (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2) :=
  fun i => (center : ℂ)*u i + (scale : ℂ)*A u i

theorem ch9_affine_commutator (x p a b : ℝ) (u : TemporalAmplitude (Fin 2)) (i : Fin 2) :
    ch9AffineObservable ch9Z x a (ch9AffineObservable ch9X p b u) i -
      ch9AffineObservable ch9X p b (ch9AffineObservable ch9Z x a u) i =
      2*(a : ℂ)*(b : ℂ)*ch9Z (ch9X u) i := by
  fin_cases i <;> norm_num [ch9AffineObservable, ch9X, ch9Z] <;> ring

theorem ch9_affine_noncommute (x p a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : TemporalAmplitude (Fin 2),
      ch9AffineObservable ch9Z x a (ch9AffineObservable ch9X p b u) ≠
      ch9AffineObservable ch9X p b (ch9AffineObservable ch9Z x a u) := by
  refine ⟨ch5Input, ?_⟩
  intro h
  have he := ch9_affine_commutator x p a b ch5Input (1 : Fin 2)
  rw [h, sub_self] at he
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hd : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hprod : (2 : ℂ)*(a : ℂ)*(b : ℂ)*(-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hd) (by norm_num)
  apply hprod
  simpa [ch9Z, ch9X, ch5Input] using he.symm

/-! ## 9.2　正の共同測定効果の不存在
一般の正の効果による共同測定を考え、鋭いモード観測と干渉観測の
両周辺確率を全ての純粋入力で再現することはできないと証明する。
状態ごとに別々の古典的結合確率を作れることとは矛盾しない。
未規格化入力も許すが、確率の二次斉次性により通常の規格化状態での条件に対応する
ことも後で証明する。
Hermitian 性さえ追加しない、より広い実二次形式の正性で障害を示す。 -/

def ch9Probe (a b : ℝ) : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then (a : ℂ) else (b : ℂ)

theorem ch9_probe_quadratic (A : Ch2Matrix (Fin 2)) (a b : ℝ) :
    ch8EffectWeight A (ch9Probe a b) =
      a^2*(A 0 0).re + a*b*((A 0 1).re+(A 1 0).re) + b^2*(A 1 1).re := by
  norm_num [ch8EffectWeight, ch2Quadratic, ch9Probe, Fin.sum_univ_two,
    Complex.add_re, Complex.mul_re, Complex.mul_im] <;> ring

theorem ch9_probe_port_zero (a b : ℝ) :
    ch8PortWeight (ch2Outer (ch9Probe a b)) 0 = (a+b)^2/2 := by
  rw [ch8_port_zero]
  norm_num [ch8DiagonalPart, ch8InterferencePart, ch2Outer, ch9Probe,
    Complex.mul_re] <;> ring

def Ch9JointSharp (G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2)) : Prop :=
  (∀ a b u, 0 ≤ ch8EffectWeight (G a b) u) ∧
  (∀ u a, (∑ b, ch8EffectWeight (G a b) u) = bornWeight u a) ∧
  (∀ u b, (∑ a, ch8EffectWeight (G a b) u) = ch8PortWeight (ch2Outer u) b)

/-- 4 個の正の共同効果から二つの鋭い測定を再現することの不可能性。
    実数成分を持つ四つの試験振幅だけで矛盾を導く。 -/
theorem ch9_no_positive_joint (G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2)) : ¬ Ch9JointSharp G := by
  rintro ⟨hpos, hz, hx⟩
  -- |1⟩: モード0が確率零なので G00 の (1,1) 成分の実部は零。
  have h1 := hz (ch9Probe 0 1) 0
  have h1a := hpos 0 0 (ch9Probe 0 1)
  have h1b := hpos 0 1 (ch9Probe 0 1)
  rw [Fin.sum_univ_two] at h1
  have hb1 : bornWeight (ch9Probe 0 1) 0 = 0 := by norm_num [bornWeight, ch9Probe]
  rw [hb1] at h1
  have hg1 : ch8EffectWeight (G 0 0) (ch9Probe 0 1) = 0 := by linarith
  have hd1 : (G 0 0 1 1).re = 0 := by
    simpa [ch9_probe_quadratic] using hg1
  -- |0⟩: モード1は零、干渉+の確率は1/2。G00 は1/2を与える。
  have h0 := hz (ch9Probe 1 0) 1
  have h0a := hpos 1 0 (ch9Probe 1 0)
  have h0b := hpos 1 1 (ch9Probe 1 0)
  rw [Fin.sum_univ_two] at h0
  have hb0 : bornWeight (ch9Probe 1 0) 1 = 0 := by norm_num [bornWeight, ch9Probe]
  rw [hb0] at h0
  have hg10 : ch8EffectWeight (G 1 0) (ch9Probe 1 0) = 0 := by linarith
  have hx0 := hx (ch9Probe 1 0) 0
  rw [Fin.sum_univ_two, hg10, add_zero, ch9_probe_port_zero] at hx0
  have hd0 : (G 0 0 0 0).re = 1/2 := by
    simpa [ch9_probe_quadratic] using hx0
  -- |0⟩-|1⟩: 干渉+の確率零。非対角実部の和が1/2でなければならない。
  have hm := hx (ch9Probe 1 (-1)) 0
  have hma := hpos 0 0 (ch9Probe 1 (-1))
  have hmb := hpos 1 0 (ch9Probe 1 (-1))
  rw [Fin.sum_univ_two, ch9_probe_port_zero] at hm
  norm_num at hm
  have hgm : ch8EffectWeight (G 0 0) (ch9Probe 1 (-1)) = 0 := by linarith
  rw [ch9_probe_quadratic, hd0, hd1] at hgm
  -- |0⟩-2|1⟩における同じ効果の値は負となり、正性と矛盾する。
  have ht := hpos 0 0 (ch9Probe 1 (-2))
  rw [ch9_probe_quadratic, hd0, hd1] at ht
  norm_num at hgm ht
  linarith

theorem ch9_no_joint_exists : ¬ ∃ G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2), Ch9JointSharp G := by
  rintro ⟨G, hG⟩
  exact ch9_no_positive_joint G hG

/-- 未規格化試験入力を使うことの正当化。規格化状態にだけ周辺条件を
    要求した場合も同じ障害が成立する。 -/
def ch9Scale {I : Type} (r : ℝ) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => (r : ℂ)*u i

theorem ch9_scale_born {I : Type} (r : ℝ) (u : TemporalAmplitude I) (i : I) :
    bornWeight (ch9Scale r u) i = r^2*bornWeight u i := by
  simp [bornWeight, ch9Scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem ch9_scale_weight {I : Type} [Fintype I] (r : ℝ) (u : TemporalAmplitude I) :
    totalWeight (ch9Scale r u) = r^2*totalWeight u := by
  unfold totalWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ch9_scale_born r u i

theorem ch9_scale_effect {I : Type} [Fintype I] (r : ℝ) (u : TemporalAmplitude I)
    (A : Ch2Matrix I) : ch8EffectWeight A (ch9Scale r u) = r^2*ch8EffectWeight A u := by
  have hq : ch2Quadratic A (ch9Scale r u) = ((r^2 : ℝ) : ℂ)*ch2Quadratic A u := by
    unfold ch2Quadratic
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [ch9Scale, star_mul, Complex.ofReal_pow]
    have hs : star (r : ℂ) = (r : ℂ) := by simp
    rw [hs]
    ring
  unfold ch8EffectWeight
  rw [hq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem ch9_scale_inner_right {I : Type} [Fintype I] (r : ℝ)
    (v u : TemporalAmplitude I) : temporalInner v (ch9Scale r u) = (r : ℂ)*temporalInner v u := by
  unfold temporalInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ch9Scale
  ring

theorem ch9_scale_port (r : ℝ) (u : TemporalAmplitude (Fin 2)) (a : Fin 2) :
    ch8PortWeight (ch2Outer (ch9Scale r u)) a = r^2*ch8PortWeight (ch2Outer u) a := by
  simp only [ch8PortWeight, ch8_effect_pure, ch9_scale_inner_right, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

def Ch9JointNormalized (G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2)) : Prop :=
  (∀ a b u, 0 ≤ ch8EffectWeight (G a b) u) ∧
  (∀ u, IsNormalized u → ∀ a, (∑ b, ch8EffectWeight (G a b) u) = bornWeight u a) ∧
  (∀ u, IsNormalized u → ∀ b,
    (∑ a, ch8EffectWeight (G a b) u) = ch8PortWeight (ch2Outer u) b)

/-- 零ベクトルの二次重み。 -/
theorem ch9_zero_effect {I : Type} [Fintype I] (A : Ch2Matrix I) :
    ch8EffectWeight A (0 : TemporalAmplitude I) = 0 := by
  simp [ch8EffectWeight, ch2Quadratic]

theorem ch9_zero_port (a : Fin 2) :
    ch8PortWeight (ch2Outer (0 : TemporalAmplitude (Fin 2))) a = 0 := by
  simp [ch8PortWeight, ch8_effect_pure, temporalInner]

theorem ch9_normalized_joint_extends (G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2))
    (h : Ch9JointNormalized G) : Ch9JointSharp G := by
  refine ⟨h.1, ?_, ?_⟩
  · intro u a
    by_cases hz : totalWeight u = 0
    · have hu := (totalWeight_eq_zero_iff u).mp hz
      rw [hu]
      simp [ch9_zero_effect, bornWeight]
    · have hw : 0 < totalWeight u := lt_of_le_of_ne (totalWeight_nonneg u) (Ne.symm hz)
      let r := (Real.sqrt (totalWeight u))⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 hw)
      have hs : r^2*totalWeight u = 1 := by
        dsimp [r]
        rw [inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hz]
      have hn : IsNormalized (ch9Scale r u) := by
        change totalWeight (ch9Scale r u) = 1
        rw [ch9_scale_weight, hs]
      have he := h.2.1 (ch9Scale r u) hn a
      simp_rw [ch9_scale_effect, ch9_scale_born] at he
      rw [← Finset.mul_sum] at he
      exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt hr)) he
  · intro u b
    by_cases hz : totalWeight u = 0
    · have hu := (totalWeight_eq_zero_iff u).mp hz
      rw [hu]
      simp [ch9_zero_effect, ch9_zero_port]
    · have hw : 0 < totalWeight u := lt_of_le_of_ne (totalWeight_nonneg u) (Ne.symm hz)
      let r := (Real.sqrt (totalWeight u))⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 hw)
      have hs : r^2*totalWeight u = 1 := by
        dsimp [r]
        rw [inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hz]
      have hn : IsNormalized (ch9Scale r u) := by
        change totalWeight (ch9Scale r u) = 1
        rw [ch9_scale_weight, hs]
      have he := h.2.2 (ch9Scale r u) hn b
      simp_rw [ch9_scale_effect, ch9_scale_port] at he
      rw [← Finset.mul_sum] at he
      exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt hr)) he

theorem ch9_no_normalized_joint (G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2)) :
    ¬ Ch9JointNormalized G := by
  intro h
  exact ch9_no_positive_joint G (ch9_normalized_joint_extends G h)

/-! ## 9.3　有限周期格子上の正準観測代数の候補
第4章のシフト・位相作用をそのまま用いる。
連続CCRではなく有限Weyl関係であり、空間並進・運動量ブーストの
実装とは独立の代数的結果。 -/

def ch9GridPermutation {d n : ℕ} (a : Fin d) : Ch4Grid d n ≃ Ch4Grid d n where
  toFun := ch4GridMove a
  invFun := fun j b => if b = a then (finRotate (n+1)).symm (j b) else j b
  left_inv := by
    intro j
    funext b
    by_cases h : b = a <;> simp [ch4GridMove, h]
  right_inv := by
    intro j
    funext b
    by_cases h : b = a <;> simp [ch4GridMove, h]

theorem ch9_grid_shift_inner {d n : ℕ} (a : Fin d) (u v : TemporalAmplitude (Ch4Grid d n)) :
    temporalInner (ch4GridShift a u) (ch4GridShift a v) = temporalInner u v := by
  unfold temporalInner ch4GridShift
  exact (ch9GridPermutation (n:=n) a).bijective.sum_comp (fun j => star (u j)*v j)

theorem ch9_grid_modulate_inner {d n : ℕ} (r : ℂ) (hr : ‖r‖ = 1) (a : Fin d)
    (u v : TemporalAmplitude (Ch4Grid d n)) :
    temporalInner (ch4GridModulate r a u) (ch4GridModulate r a v) = temporalInner u v := by
  unfold temporalInner
  apply Finset.sum_congr rfl
  intro j _
  have hn : ‖r^(j a).val‖ = 1 := by rw [norm_pow, hr, one_pow]
  have hp : r^(j a).val * star (r^(j a).val) = 1 := by
    rw [ch2_mul_star_self, hn]
    norm_num
  simp only [ch4GridModulate, star_mul]
  calc
    _ = (r^(j a).val * star (r^(j a).val)) * (star (u j)*v j) := by ring
    _ = _ := by rw [hp, one_mul]

def ch9GridShiftLinear (d n : ℕ) (a : Fin d) :
    TemporalAmplitude (Ch4Grid d n) →ₗ[ℂ] TemporalAmplitude (Ch4Grid d n) where
  toFun := ch4GridShift a
  map_add' := by intro u v; rfl
  map_smul' := by intro c u; rfl

def ch9GridModulateLinear (d n : ℕ) (r : ℂ) (a : Fin d) :
    TemporalAmplitude (Ch4Grid d n) →ₗ[ℂ] TemporalAmplitude (Ch4Grid d n) where
  toFun := ch4GridModulate r a
  map_add' := by
    intro u v
    funext j
    change r^(j a).val * (u j+v j) = r^(j a).val*u j+r^(j a).val*v j
    ring
  map_smul' := by
    intro c u
    funext j
    change r^(j a).val * (c*u j) = c*(r^(j a).val*u j)
    ring

theorem ch9_grid_shift_injective {d n : ℕ} (a : Fin d) :
    Function.Injective (ch9GridShiftLinear d n a) :=
  ch5_innerPreserving_injective _ (ch9_grid_shift_inner a)

theorem ch9_grid_modulate_injective {d n : ℕ} (r : ℂ) (hr : ‖r‖ = 1) (a : Fin d) :
    Function.Injective (ch9GridModulateLinear d n r a) :=
  ch5_innerPreserving_injective _ (ch9_grid_modulate_inner r hr a)

theorem ch9_grid_shift_weight {d n : ℕ} (a : Fin d) (u : TemporalAmplitude (Ch4Grid d n)) :
    totalWeight (ch4GridShift a u) = totalWeight u :=
  ch5_innerPreserving_weight _ (ch9_grid_shift_inner a) u

theorem ch9_grid_modulate_weight {d n : ℕ} (r : ℂ) (hr : ‖r‖ = 1) (a : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) : totalWeight (ch4GridModulate r a u) = totalWeight u :=
  ch5_innerPreserving_weight _ (ch9_grid_modulate_inner r hr a) u

theorem ch9_grid_root_weyl {d n : ℕ} (a b : Fin d) (u : TemporalAmplitude (Ch4Grid d n)) :
    ch4GridShift a (ch4GridModulate (ch4Root n) b u) =
      fun j => (if a=b then ch4Root n else 1) * ch4GridModulate (ch4Root n) b (ch4GridShift a u) j :=
  ch4_grid_weyl _ (ch4_root_pow n) a b u

theorem ch9_grid_noncommute {d n : ℕ} (hn : 1 ≤ n) (a : Fin d) :
    ∃ u : TemporalAmplitude (Ch4Grid d n),
      ch4GridShift a (ch4GridModulate (ch4Root n) a u) ≠
      ch4GridModulate (ch4Root n) a (ch4GridShift a u) := by
  refine ⟨fun _ => 1, ?_⟩
  intro h
  have he := congrFun ((ch9_grid_root_weyl a a (fun _ => 1)).symm.trans h)
    (fun _ : Fin d => (0 : Fin (n+1)))
  have hr : ch4Root n = 1 := by simpa [ch4GridModulate, ch4GridShift] using he
  exact ch4_root_ne_one n hn hr

/-- 有限格子の添字確率の共変性。シフトは引き戻しの符号規約。 -/
theorem ch9_grid_probability_shift {d n : ℕ} (a : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) (j : Ch4Grid d n) :
    bornWeight (ch4GridShift a u) j = bornWeight u (ch4GridMove a j) := rfl

theorem ch9_grid_probability_modulate {d n : ℕ} (r : ℂ) (hr : ‖r‖ = 1) (a : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) (j : Ch4Grid d n) :
    bornWeight (ch4GridModulate r a u) j = bornWeight u j := by
  simp [bornWeight, ch4GridModulate, norm_pow, hr]

/-- Fourier 型モードはシフトの固有モード。位置・運動量候補の対応の一部。
    完全基底・連続極限・自己共役対数の一意性はここでは主張しない。 -/
theorem ch9_fourier_shift_eigen (n : ℕ) (k j : Fin (n+1)) :
    ch4Shift (ch4FourierMode n k) j = ch4Root n^k.val * ch4FourierMode n k j :=
  ch4_mode_shift _ (ch4_fourier_root_pow n k) j

/-! ## 9.4　質量殻・保存則・一般時計読みとの整合性
任意の置換の引き戻しが許容部分空間を保存する条件を求める。
単なる内積保存だけでは質量殻や共役量の保存を保証しない。 -/

def Ch9Support {I : Type} (allowed : I → Prop) (u : TemporalAmplitude I) : Prop :=
  ∀ i, ¬ allowed i → u i = 0

def ch9Pull {I : Type} (σ : I → I) (u : TemporalAmplitude I) : TemporalAmplitude I :=
  fun i => u (σ i)

theorem ch9_pull_support_iff {I : Type} (allowed : I → Prop) (σ : I → I) :
    (∀ u : TemporalAmplitude I, Ch9Support allowed u → Ch9Support allowed (ch9Pull σ u)) ↔
      ∀ i, allowed (σ i) → allowed i := by
  classical
  constructor
  · intro h i hi
    by_contra hn
    have hs : Ch9Support allowed (basisAmplitude (σ i)) := by
      intro j hj
      have hne : j ≠ σ i := fun he => hj (he.symm ▸ hi)
      simp [basisAmplitude, hne]
    have he := h (basisAmplitude (σ i)) hs i hn
    change basisAmplitude (σ i) (σ i) = 0 at he
    simp [basisAmplitude] at he
  · intro h u hu i hi
    exact hu (σ i) (fun hs => hi (h i hs))

theorem ch9_pull_charge_iff {I : Type} (q : I → ℝ) (σ : I → I) :
    (∀ u : TemporalAmplitude I,
      ch5DiagonalAction q (ch9Pull σ u) = ch9Pull σ (ch5DiagonalAction q u)) ↔
    ∀ i, q i = q (σ i) := by
  constructor
  · intro h i
    have he := congrFun (h (fun _ => 1)) i
    change (q i : ℂ)*1 = (q (σ i) : ℂ)*1 at he
    simp only [mul_one] at he
    exact_mod_cast he
  · intro h u
    funext i
    change (q i : ℂ)*u (σ i) = (q (σ i) : ℂ)*u (σ i)
    rw [h i]

theorem ch9_pull_charge_conserved {I : Type} [Fintype I] (q : I → ℝ) (σ : I ≃ I)
    (hq : ∀ i, q i = q (σ i)) (u : TemporalAmplitude I) :
    ch5Expectation q (ch9Pull σ u) = ch5Expectation q u := by
  have hi : Ch5InnerPreserving (ch9Pull σ) := by
    intro v w
    unfold temporalInner ch9Pull
    exact σ.bijective.sum_comp (fun i => star (v i)*w i)
  exact ch5_expectation_preserved q _ hi ((ch9_pull_charge_iff q σ).mpr hq) u

theorem ch9_grid_shell_support_iff {d n : ℕ} (b : ModelParameters) (p : Vec3)
    (E : Ch4Grid d n → EnergyVector) (a : Fin d) :
    (∀ u, Ch9Support (fun j => onFreeMassShell b p (E j)) u →
      Ch9Support (fun j => onFreeMassShell b p (E j)) (ch4GridShift a u)) ↔
    ∀ j, onFreeMassShell b p (E (ch4GridMove a j)) → onFreeMassShell b p (E j) :=
  ch9_pull_support_iff _ (ch4GridMove a)

/-- 位相乗算は許容支持を壊さない。単位絶対値なら対角統計も不変。 -/
theorem ch9_grid_modulate_support {d n : ℕ} (allowed : Ch4Grid d n → Prop) (r : ℂ)
    (a : Fin d) (u : TemporalAmplitude (Ch4Grid d n)) (hu : Ch9Support allowed u) :
    Ch9Support allowed (ch4GridModulate r a u) := by
  intro j hj
  change r^(j a).val * u j = 0
  rw [hu j hj, mul_zero]

theorem ch9_grid_modulate_read {d n : ℕ} (r : ℂ) (hr : ‖r‖ = 1) (a : Fin d)
    (read : (Ch4Grid d n → ℝ) → ℝ) :
    Ch7KeepsRead (fun u : TemporalAmplitude (Ch4Grid d n) => read (bornWeight u))
      (ch4GridModulate r a) := by
  intro u
  apply congrArg read
  funext j
  exact ch9_grid_probability_modulate r hr a u j

/-- シフトで保存される対角量なら、その期待値からの任意の時計読みも保存される。
    これが物理的な古典時計であることは要求も証明もしない。 -/
theorem ch9_grid_shift_read {d n : ℕ} (q : Ch4Grid d n → ℝ) (a : Fin d)
    (hq : ∀ j, q j = q (ch4GridMove a j)) (read : ℝ → ℝ) :
    Ch7KeepsRead (fun u : TemporalAmplitude (Ch4Grid d n) => read (ch5Expectation q u))
      (ch4GridShift a) := by
  intro u
  apply congrArg read
  exact ch9_pull_charge_conserved q (ch9GridPermutation a) hq u

/-- 二モードの干渉検出器自体を閉じた系の保存演算子と見なすと、異なる q を
    直接混合できない。検出装置を含む全保存量への拡張は後続章で扱う。 -/
theorem ch9_binary_detector_selection_obstruction (q : Fin 2 → ℝ) (hq : q 0 ≠ q 1) :
    ¬ Ch5Selection q (ch8DetectorMatrix (ch6BinaryKet (ch6ClockScale (Fin 2)))) := by
  intro h
  have he := h 0 1 hq
  have hs : ch6ClockScale (Fin 2) ≠ 0 := ne_of_gt (ch6_clockScale_pos (Fin 2))
  have hc : (ch6ClockScale (Fin 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  apply hc
  simpa [ch8DetectorMatrix, ch6BinaryKet] using he

/-- 二つの時間モードが同じ古典運動量の自由質量殻に載る場合、
    Z と X の双方は規格化された物理状態の集合を保つ。
    異なる個別共役量の保存はこの定理の内容ではない。 -/
theorem ch9_binary_shell_closed (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F)
    (u : TemporalAmplitude (Fin 2)) (hu : IsNormalized u) :
    Ch2AmplitudePhysical (ch2Allowed b (ch8Labels p E F)) (fun _ => ch9Z u) ∧
    Ch2AmplitudePhysical (ch2Allowed b (ch8Labels p E F)) (fun _ => ch9X u) := by
  change totalWeight u = 1 at hu
  constructor
  · refine ⟨?_, ?_⟩
    · simpa [ch2TotalWeight, ch2BlockWeight, ch9_z_weight] using hu
    · intro z i hi
      exact (hi (ch8_all_allowed b p E F hE hF z i)).elim
  · refine ⟨?_, ?_⟩
    · simpa [ch2TotalWeight, ch2BlockWeight, ch9_x_weight] using hu
    · intro z i hi
      exact (hi (ch8_all_allowed b p E F hE hF z i)).elim

/-! ## 9.5　容量と物理同定の未決仕様
第三章の次元障害と第四章の構成を接続する。3方向の有限 Weyl 関係を
実現する代数は構成できるが、2方向の格子では同一 N の容量条件に届かない。
三方向格子の容量だけから物理的な時間次元の必要性は結論しない。 -/

theorem ch9_two_grid_insufficient (n : ℕ) (hn : 1 ≤ n) :
    ¬ (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid 2 n)) :=
  ch4_two_grid_capacity_obstruction n hn

theorem ch9_three_grid_weyl_certificate (n : ℕ) :
    Module.finrank ℂ (TemporalAmplitude (Ch4Grid 3 n)) = (n+1)^3 ∧
    (∀ a : Fin 3, Ch5InnerPreserving (ch4GridShift (n:=n) a)) ∧
    (∀ a : Fin 3, Ch5InnerPreserving (ch4GridModulate (n:=n) (ch4Root n) a)) ∧
    (∀ (a b : Fin 3) (u : TemporalAmplitude (Ch4Grid 3 n)),
      ch4GridShift a (ch4GridModulate (ch4Root n) b u) =
        fun j => (if a=b then ch4Root n else 1) * ch4GridModulate (ch4Root n) b (ch4GridShift a u) j) ∧
    (∀ (a b : Fin 3) (u : TemporalAmplitude (Ch4Grid 3 n)),
      ch4GridShift a (ch4GridShift b u) = ch4GridShift b (ch4GridShift a u)) ∧
    (∀ (a b : Fin 3) (u : TemporalAmplitude (Ch4Grid 3 n)),
      ch4GridModulate (ch4Root n) a (ch4GridModulate (ch4Root n) b u) =
        ch4GridModulate (ch4Root n) b (ch4GridModulate (ch4Root n) a u)) := by
  exact ⟨ch4_three_grid_capacity n, fun a => ch9_grid_shift_inner a,
    fun a => ch9_grid_modulate_inner _ (ch4_root_norm n) a,
    ch9_grid_root_weyl, ch4_grid_shift_commute, ch4_grid_modulate_commute (ch4Root n)⟩

/-- 実際の物理変換と、時間側候補の振幅表現との対応を同時に検査する仕様。
    mapState の全射性と異なる二つの密度行列を要求して自明な模型を除く。
    ここでの physical は物理状態の集合、target は許容される規格化候補集合。
    実測の位置・運動量分布は下の別仕様で検査する。 -/
def Ch9PhysicalWeylGoal {S : Type} (d n : ℕ) (physical : S → Prop)
    (clock : S → ℝ) (mapState : S → TemporalAmplitude (Ch4Grid d n))
    (target : TemporalAmplitude (Ch4Grid d n) → Prop)
    (actualShift actualBoost : Fin d → S → S) : Prop :=
  (∃ s, physical s) ∧
  (∀ s, physical s → target (mapState s) ∧ IsNormalized (mapState s)) ∧
  (∀ u, target u → ∃ s, physical s ∧ mapState s = u) ∧
  (∃ u v, target u ∧ target v ∧ ch2Outer u ≠ ch2Outer v) ∧
  (∀ a, Ch7KeepsRead clock (actualShift a) ∧ Ch7KeepsRead clock (actualBoost a)) ∧
  ∀ a s, physical s →
    physical (actualShift a s) ∧ physical (actualBoost a s) ∧
    mapState (actualShift a s) = ch4GridShift a (mapState s) ∧
    mapState (actualBoost a s) = ch4GridModulate (ch4Root n) a (mapState s)

/-- 位置候補と運動量候補の較正を同一物理状態で検査する仕様。
    detector labels に値を割り当てただけではこの物理同定は保証されない。 -/
def Ch9ObservableIdentification {S R X P : Type} [Fintype R]
    (physical : S → Prop) (calX : R → X → Prop) (calP : R → P → Prop)
    (locX : R → X) (locP : R → P) (candidateX candidateP : S → R → ℝ)
    (actualX : S → X → ℝ) (actualP : S → P → ℝ) : Prop :=
  Ch8PositionIdentification physical calX locX candidateX actualX ∧
  Ch8PositionIdentification physical calP locP candidateP actualP

/-- 二値の観測確率を共同に再現する正の効果が存在するなら矛盾する。
    物理的位置・運動量がこれらの読出しと同定された場合にのみ適用する。 -/
theorem ch9_identified_joint_obstruction (G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2))
    (actualX actualP : TemporalAmplitude (Fin 2) → Fin 2 → ℝ)
    (hX : ∀ u a, actualX u a = bornWeight u a)
    (hP : ∀ u b, actualP u b = ch8PortWeight (ch2Outer u) b)
    (hp : ∀ a b u, 0 ≤ ch8EffectWeight (G a b) u)
    (hleft : ∀ u a, (∑ b, ch8EffectWeight (G a b) u) = actualX u a)
    (hright : ∀ u b, (∑ a, ch8EffectWeight (G a b) u) = actualP u b) : False := by
  apply ch9_no_positive_joint G
  exact ⟨hp, fun u a => (hleft u a).trans (hX u a), fun u b => (hright u b).trans (hP u b)⟩

/-! ## 9.6　限定的統合
二モードの非両立性、古典直接観測の可換性、有限 CCR の障害を明示する。
質量殻を満たす二モードでの支持は第8章により構成可能。
ここで全保存量を交換する実際の測定装置まで実現したとは主張しない。 -/

theorem ch09_observable_certificate (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch2AmplitudePhysical (ch2Allowed b (ch8Labels p E F)) ch2PairAmplitude ∧
    Ch8TraceResolution (ch6BinaryKet (ch6ClockScale (Fin 2))) ∧
    Ch5InnerPreserving ch9Z ∧ Ch5InnerPreserving ch9X ∧
    (∃ u : TemporalAmplitude (Fin 2), ch9Z (ch9X u) ≠ ch9X (ch9Z u)) ∧
    (¬ ∃ G : Fin 2 → Fin 2 → Ch2Matrix (Fin 2), Ch9JointSharp G) ∧
    (∀ A B : Ch2Matrix (Fin 2),
      ¬ (∀ i, ch3Commutator A B i i = Complex.I * (b.hbar : ℂ))) := by
  exact ⟨ch8_pair_physical b p E F hE hF, ch8_binary_resolution, ch9_z_inner, ch9_x_inner,
    ch9_noncommute, ch9_no_joint_exists, ch3_finite_physical_ccr_impossible b⟩

/-! ## 9.7　公理依存監査
以下はコンパイル後の検査命令であって、検査結果ではない。 -/

#print axioms ch9_z_inner
#print axioms ch9_x_inner
#print axioms ch9_anticommute
#print axioms ch9_noncommute
#print axioms ch9_mode_project_idempotent
#print axioms ch9_fringe_project_idempotent
#print axioms ch9_mode_project_complete
#print axioms ch9_fringe_project_complete
#print axioms ch9_mode_project_orthogonal
#print axioms ch9_fringe_project_orthogonal
#print axioms ch9_mode_project_probability
#print axioms ch9_fringe_project_probability
#print axioms ch9_x_mode_swap
#print axioms ch9_z_mode_fixed
#print axioms ch9_z_port_swap
#print axioms ch9_affine_commutator
#print axioms ch9_affine_noncommute
#print axioms ch9_probe_quadratic
#print axioms ch9_no_positive_joint
#print axioms ch9_no_joint_exists
#print axioms ch9_normalized_joint_extends
#print axioms ch9_no_normalized_joint
#print axioms ch9_grid_shift_inner
#print axioms ch9_grid_modulate_inner
#print axioms ch9_grid_shift_injective
#print axioms ch9_grid_modulate_injective
#print axioms ch9_grid_root_weyl
#print axioms ch9_grid_noncommute
#print axioms ch9_grid_probability_shift
#print axioms ch9_grid_probability_modulate
#print axioms ch9_fourier_shift_eigen
#print axioms ch9_pull_support_iff
#print axioms ch9_pull_charge_iff
#print axioms ch9_grid_shell_support_iff
#print axioms ch9_grid_modulate_read
#print axioms ch9_grid_shift_read
#print axioms ch9_binary_detector_selection_obstruction
#print axioms ch9_binary_shell_closed
#print axioms ch9_two_grid_insufficient
#print axioms ch9_three_grid_weyl_certificate
#print axioms ch9_identified_joint_obstruction
#print axioms ch09_observable_certificate

end TemporalReconstruction
