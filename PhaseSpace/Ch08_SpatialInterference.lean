module

public import PhaseSpace.Ch07_TemporalSpatialPhase

/-!
# 第三部　時間的構造からの空間的量子性の導出
# 第八章　時間的構造からの空間的広がりと干渉の生成
## 十二次元拡張相空間における量子力学の幾何学的再構成

想定環境：Lean 4.37.0-rc1 / 対応 Mathlib。実コンパイルは未確認。

### 継承する条件と本章の追加構成条件
第一〜第七章の仮定・比較条件を継承する。空間ラベル z は古典的なまま。
D1. 有限の検出結果 R と、時間側の検出ベクトル c_r を比較する。
    混合状態の Born 型読出しを第二章の二次形式で定める。
    読出し族の完全性を明示する。任意の族が完全とは限らない。
D2. 二モードの具体例では二つの符号付き検出ベクトルを採る。
    これは時間側の相対位相に感応する測定の候補であり、物理的な
    検出器の局所相互作用やエネルギー授受を導出したものではない。
D3. 検出結果に候補位置を割り当て、確率分布を押し出す。
    その位置が独立に較正された物理的位置であるかは未決仕様。
    出力ポート分布・入力の古典的位置分布・連続空間の波動関数を区別する。

### 証明範囲
一般有限読出しの正性・完全性・純粋状態との対応・凸線形性、
古典位置周辺確率の不変性、二モード干渉と非対角成分、
第五〜七章に整合する位相感応の例、混合による干渉項の相殺、
候補位置分布の正性・規格化と二位置分散、古典的速度射影の限界。
射影時計は特殊例。古典時計の方向を基礎仮定に固定しない。

空間波動関数・空間CCR・de Broglie関係を新規の物理仮定にしない。
位相感応する時間側の測定を構成できても、実空間の位置観測を
導出したことにはならない。検出器を含む全保存量の保存、質量殻に
整合する操作の実装、独立に較正された位置との対応、並進共変性、
連続位置分布への極限は後続章の課題。Goal は未証明の仕様である。

実行：lake build +PhaseSpace.Ch08_SpatialInterference
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 8.1　一般有限検出と Born 型読出し -/

/-- 時間側の検出ベクトルによる混合ブロックの非規格化確率。 -/
def ch8EffectWeight {I : Type} [Fintype I] (A : Ch2Matrix I)
    (v : TemporalAmplitude I) : ℝ := (ch2Quadratic A v).re

/-- 混合状態にも適用できる読出し族の完全性の検査条件。
    これは入力条件。具体的な二結果族については後で証明する。 -/
def Ch8TraceResolution {I R : Type} [Fintype I] [Fintype R]
    (c : R → TemporalAmplitude I) : Prop :=
  ∀ A : Ch2Matrix I, (∑ r, ch8EffectWeight A (c r)) = ch2Trace A

theorem ch8_effect_pure {I : Type} [Fintype I]
    (u v : TemporalAmplitude I) :
    ch8EffectWeight (ch2Outer u) v = ‖temporalInner v u‖^2 := by
  unfold ch8EffectWeight
  rw [ch2_outer_quadratic, ch2_mul_star_self, Complex.ofReal_re]

theorem ch8_resolution_pure {I R : Type} [Fintype I] [Fintype R]
    (c : R → TemporalAmplitude I) (hc : Ch8TraceResolution c) :
    Ch6ClockResolution c := by
  intro u
  calc
    (∑ r, ‖temporalInner (c r) u‖^2) =
        ∑ r, ch8EffectWeight (ch2Outer u) (c r) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (ch8_effect_pure u (c r)).symm
    _ = ch2Trace (ch2Outer u) := hc _
    _ = totalWeight u := ch2_outer_trace u

theorem ch8_effect_mix {I : Type} [Fintype I] (r : ℝ)
    (A B : Ch2Matrix I) (v : TemporalAmplitude I) :
    ch8EffectWeight (ch2MixMatrix r A B) v =
      r * ch8EffectWeight A v + (1-r) * ch8EffectWeight B v := by
  unfold ch8EffectWeight
  rw [ch2_mix_quadratic]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- 古典ラベル z を記録した上で時間側の検出結果 r を読む。 -/
def ch8JointRead {Z I R : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (z : Z) (r : R) : ℝ := ch8EffectWeight (ρ.entries z) (c z r)

def ch8ReadProbability {Z I R : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I) (r : R) : ℝ :=
  ∑ z, ch8JointRead ρ c z r

theorem ch8_joint_read_nonneg {Z I R : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (z : Z) (r : R) : 0 ≤ ch8JointRead ρ c z r := ρ.positive z (c z r)

theorem ch8_joint_read_marginal {Z I R : Type}
    [Fintype Z] [Fintype I] [Fintype R]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (hc : ∀ z, Ch8TraceResolution (c z)) (z : Z) :
    (∑ r, ch8JointRead ρ c z r) = ch2SpatialProbability ρ z := hc z _

theorem ch8_read_nonneg {Z I R : Type} [Fintype Z] [Fintype I]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (r : R) : 0 ≤ ch8ReadProbability ρ c r := by
  unfold ch8ReadProbability
  exact Finset.sum_nonneg (fun z _ => ch8_joint_read_nonneg ρ c z r)

theorem ch8_read_normalized {Z I R : Type}
    [Fintype Z] [Fintype I] [Fintype R]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (hc : ∀ z, Ch8TraceResolution (c z)) :
    (∑ r, ch8ReadProbability ρ c r) = 1 := by
  unfold ch8ReadProbability
  rw [Finset.sum_comm]
  simp_rw [ch8_joint_read_marginal ρ c hc]
  exact ch2_spatial_normalized ρ

theorem ch8_read_bounds {Z I R : Type}
    [Fintype Z] [Fintype I] [Fintype R]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (hc : ∀ z, Ch8TraceResolution (c z)) (r : R) :
    0 ≤ ch8ReadProbability ρ c r ∧ ch8ReadProbability ρ c r ≤ 1 := by
  classical
  refine ⟨ch8_read_nonneg ρ c r, ?_⟩
  rw [← ch8_read_normalized ρ c hc]
  exact Finset.single_le_sum (fun j _ => ch8_read_nonneg ρ c j) (Finset.mem_univ r)

/-! ## 8.2　二結果検出と干渉項
係数 1/2 は非規格化ベクトル (1,±1) の効果を規格化する。
完全性は一般行列に対する恒等式として証明する。 -/

def ch8PortWeight (A : Ch2Matrix (Fin 2)) (r : Fin 2) : ℝ :=
  ch8EffectWeight A (ch6BinaryKet 1 r) / 2

def ch8DiagonalPart (A : Ch2Matrix (Fin 2)) : ℝ := (A 0 0).re + (A 1 1).re

def ch8InterferencePart (A : Ch2Matrix (Fin 2)) : ℝ := (A 0 1).re + (A 1 0).re

theorem ch8_port_zero (A : Ch2Matrix (Fin 2)) :
    ch8PortWeight A 0 = (ch8DiagonalPart A + ch8InterferencePart A)/2 := by
  norm_num [ch8PortWeight, ch8EffectWeight, ch2Quadratic, ch6BinaryKet,
    Fin.sum_univ_two, ch8DiagonalPart, ch8InterferencePart, Complex.add_re] <;> ring

theorem ch8_port_one (A : Ch2Matrix (Fin 2)) :
    ch8PortWeight A 1 = (ch8DiagonalPart A - ch8InterferencePart A)/2 := by
  norm_num [ch8PortWeight, ch8EffectWeight, ch2Quadratic, ch6BinaryKet,
    Fin.sum_univ_two, ch8DiagonalPart, ch8InterferencePart,
    Complex.add_re, Complex.sub_re, Complex.neg_re] <;> ring

theorem ch8_port_nonneg (A : Ch2Matrix (Fin 2))
    (hA : ∀ v, 0 ≤ (ch2Quadratic A v).re) (r : Fin 2) : 0 ≤ ch8PortWeight A r := by
  unfold ch8PortWeight ch8EffectWeight
  exact div_nonneg (hA _) (by norm_num)

theorem ch8_port_sum (A : Ch2Matrix (Fin 2)) :
    (∑ r, ch8PortWeight A r) = ch2Trace A := by
  rw [Fin.sum_univ_two, ch8_port_zero, ch8_port_one]
  simp only [ch2Trace, Fin.sum_univ_two, ch8DiagonalPart]
  ring

theorem ch8_port_mix (t : ℝ) (A B : Ch2Matrix (Fin 2)) (r : Fin 2) :
    ch8PortWeight (ch2MixMatrix t A B) r =
      t * ch8PortWeight A r + (1-t) * ch8PortWeight B r := by
  unfold ch8PortWeight
  rw [ch8_effect_mix]
  ring

/-- 規格化ベクトル (r,r),(r,-r) の二結果読出しへ接続する。 -/
theorem ch8_binary_effect_scale (A : Ch2Matrix (Fin 2)) (s : ℝ) (r : Fin 2) :
    ch8EffectWeight A (ch6BinaryKet s r) =
      s^2 * ch8EffectWeight A (ch6BinaryKet 1 r) := by
  have h (i : Fin 2) : ch6BinaryKet s r i = (s : ℂ) * ch6BinaryKet 1 r i := by
    by_cases hi : i = 0 <;> by_cases hr : r = 0 <;> simp [ch6BinaryKet, hi, hr]
  have hq : ch2Quadratic A (ch6BinaryKet s r) =
      ((s^2 : ℝ) : ℂ) * ch2Quadratic A (ch6BinaryKet 1 r) := by
    unfold ch2Quadratic
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h i, h j, star_mul]
    push_cast
    have hs : star (s : ℂ) = (s : ℂ) := by simp
    rw [hs]
    ring
  unfold ch8EffectWeight
  rw [hq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem ch8_binary_resolution :
    Ch8TraceResolution (ch6BinaryKet (ch6ClockScale (Fin 2))) := by
  intro A
  have hs : ch6ClockScale (Fin 2)^2 = 1/2 := by
    have h := ch6_binary_scale
    linarith
  calc
    _ = ∑ r, ch8PortWeight A r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [ch8_binary_effect_scale, hs, ch8PortWeight]
      ring
    _ = _ := ch8_port_sum A

theorem ch8_binary_effect_eq_port (A : Ch2Matrix (Fin 2)) (r : Fin 2) :
    ch8EffectWeight A (ch6BinaryKet (ch6ClockScale (Fin 2)) r) = ch8PortWeight A r := by
  have hs : ch6ClockScale (Fin 2)^2 = 1/2 := by
    have h := ch6_binary_scale
    linarith
  rw [ch8_binary_effect_scale, hs, ch8PortWeight]
  ring

/-- 同じ対角確率でも、非対角成分の実部の和が異なれば検出確率は異なる。 -/
theorem ch8_port_distinguishes (A B : Ch2Matrix (Fin 2))
    (hd : ch8DiagonalPart A = ch8DiagonalPart B)
    (hc : ch8InterferencePart A ≠ ch8InterferencePart B) :
    ch8PortWeight A 0 ≠ ch8PortWeight B 0 := by
  intro h
  rw [ch8_port_zero, ch8_port_zero, hd] at h
  apply hc
  linarith

/-- 非対角成分がなければ、二結果の出力重みは等しい。 -/
theorem ch8_diagonal_no_fringe (A : Ch2Matrix (Fin 2))
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) :
    ch8PortWeight A 0 = ch8PortWeight A 1 := by
  rw [ch8_port_zero, ch8_port_one]
  simp [ch8InterferencePart, h01, h10]

/-- 検出ベクトルを行に持つ候補検出演算子。装置の力学的実装ではない。 -/
def ch8DetectorApply {I R : Type} [Fintype I]
    (c : R → TemporalAmplitude I) (u : TemporalAmplitude I) : TemporalAmplitude R :=
  fun r => temporalInner (c r) u

theorem ch8_detector_born {I R : Type} [Fintype I]
    (c : R → TemporalAmplitude I) (u : TemporalAmplitude I) (r : R) :
    bornWeight (ch8DetectorApply c u) r = ch8EffectWeight (ch2Outer u) (c r) :=
  (ch8_effect_pure u (c r)).symm

theorem ch8_detector_weight {I R : Type} [Fintype I] [Fintype R]
    (c : R → TemporalAmplitude I) (hc : Ch8TraceResolution c) (u : TemporalAmplitude I) :
    totalWeight (ch8DetectorApply c u) = totalWeight u :=
  ch8_resolution_pure c hc u

/-- 同じ時間側モード空間での線形検出候補を第五章の行列作用に接続する。 -/
def ch8DetectorMatrix {I : Type} (c : I → TemporalAmplitude I) : Ch2Matrix I :=
  fun r i => star (c r i)

theorem ch8_detector_matrix_apply {I : Type} [Fintype I]
    (c : I → TemporalAmplitude I) (u : TemporalAmplitude I) :
    ch5Apply (ch8DetectorMatrix c) u = ch8DetectorApply c u := rfl

theorem ch8_binary_detector_weight (u : TemporalAmplitude (Fin 2)) :
    totalWeight (ch5Apply (ch8DetectorMatrix (ch6BinaryKet (ch6ClockScale (Fin 2)))) u) =
      totalWeight u := by
  rw [ch8_detector_matrix_apply]
  exact ch8_detector_weight _ ch8_binary_resolution u

/-! ## 8.3　具体的な干渉と確率的混合の区別
第二章の (3/5,4/5) と位相反転 (3/5,-4/5) を用いる。
異なる古典ラベルの振幅を加えているわけではない。 -/

def ch8Before : Ch2Matrix (Fin 2) := ch2Outer (ch2PairAmplitude ())
def ch8After : Ch2Matrix (Fin 2) := ch2Outer (ch2Rephase ch2PairSign ch2PairAmplitude ())
def ch8Incoherent : Ch2Matrix (Fin 2) := ch2MixMatrix (1/2) ch8Before ch8After

theorem ch8_before_diagonal : ch8DiagonalPart ch8Before = 1 := by
  norm_num [ch8DiagonalPart, ch8Before, ch2Outer, ch2PairAmplitude,
    Complex.mul_re, Complex.star_def]

theorem ch8_after_diagonal : ch8DiagonalPart ch8After = 1 := by
  norm_num [ch8DiagonalPart, ch8After, ch2Outer, ch2PairAmplitude,
    ch2Rephase, ch2PairSign, Complex.mul_re, Complex.mul_im, Complex.star_def]

theorem ch8_before_interference : ch8InterferencePart ch8Before = 24/25 := by
  norm_num [ch8InterferencePart, ch8Before, ch2Outer, ch2PairAmplitude,
    Complex.mul_re, Complex.star_def]

theorem ch8_after_interference : ch8InterferencePart ch8After = -(24/25) := by
  norm_num [ch8InterferencePart, ch8After, ch2Outer, ch2PairAmplitude,
    ch2Rephase, ch2PairSign, Complex.mul_re, Complex.mul_im, Complex.star_def]

theorem ch8_before_ports :
    ch8PortWeight ch8Before 0 = 49/50 ∧ ch8PortWeight ch8Before 1 = 1/50 := by
  rw [ch8_port_zero, ch8_port_one, ch8_before_diagonal, ch8_before_interference]
  norm_num

theorem ch8_after_ports :
    ch8PortWeight ch8After 0 = 1/50 ∧ ch8PortWeight ch8After 1 = 49/50 := by
  rw [ch8_port_zero, ch8_port_one, ch8_after_diagonal, ch8_after_interference]
  norm_num

theorem ch8_incoherent_ports :
    ch8PortWeight ch8Incoherent 0 = 1/2 ∧ ch8PortWeight ch8Incoherent 1 = 1/2 := by
  unfold ch8Incoherent
  rw [ch8_port_mix, ch8_port_mix, ch8_before_ports.1, ch8_before_ports.2,
    ch8_after_ports.1, ch8_after_ports.2]
  norm_num

theorem ch8_incoherent_offdiag : ch8Incoherent 0 1 = 0 ∧ ch8Incoherent 1 0 = 0 := by
  constructor <;>
    norm_num [ch8Incoherent, ch8Before, ch8After, ch2MixMatrix, ch2Outer,
      ch2Rephase, ch2PairSign, ch2PairAmplitude] <;> push_cast <;> ring

/-! ## 8.4　自由質量殻と固定時計の下での読出しの非自明性
全モードに同一の古典運動量を割り当てる。異なる時間モードを持つ
同一古典ラベルの状態。観測エネルギーの同定はしない。 -/

def ch8Labels (p E F : Vec3) : Ch2Labels Unit (Fin 2) where
  position := fun _ => 0
  momentum := fun _ => p
  energy := ch7BinaryFamily E F

theorem ch8_all_allowed (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (z : Unit) (i : Fin 2) :
    ch2Allowed b (ch8Labels p E F) z i := by
  by_cases h : i = 0 <;> simp [ch2Allowed, ch8Labels, ch7BinaryFamily, h, hE, hF]

theorem ch8_pair_physical (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch2AmplitudePhysical (ch2Allowed b (ch8Labels p E F)) ch2PairAmplitude := by
  refine ⟨ch2_pairAmplitude_normalized, ?_⟩
  intro z i hn
  exact (hn (ch8_all_allowed b p E F hE hF z i)).elim

def ch8PhysicalBefore (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch2PhysicalState (ch2Allowed b (ch8Labels p E F)) :=
  ch2StateOfAmplitude _ _ (ch8_pair_physical b p E F hE hF)

def ch8PhysicalAfter (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch2PhysicalState (ch2Allowed b (ch8Labels p E F)) :=
  ch2RephasePhysical _ ch2PairSign ch2_pairSign_norm (ch8PhysicalBefore b p E F hE hF)

/-- 一般の対角統計に基づく読みを保つ位相反転の候補。 -/
theorem ch8_sign_read_fixed (read : (Unit → Fin 2 → ℝ) → ℝ) :
    Ch7KeepsRead (fun ρ : Ch2HybridState Unit (Fin 2) => read (ch2JointProbability ρ))
      (ch2RephaseState ch2PairSign ch2_pairSign_norm) :=
  ch7_joint_read_fixed read ch2PairSign ch2_pairSign_norm

theorem ch8_physical_direct_unchanged (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (z : Unit) (i : Fin 2) :
    ch2JointProbability (ch8PhysicalAfter b p E F hE hF).val z i =
      ch2JointProbability (ch8PhysicalBefore b p E F hE hF).val z i :=
  ch2_rephaseState_joint ch2PairSign ch2_pairSign_norm _ z i

/-- 密度行列の位相反転と振幅の位相反転の一致。 -/
theorem ch8_rephase_outer_eq {I : Type} (s u : TemporalAmplitude I) :
    ch2RephaseMatrix s (ch2Outer u) = ch2Outer (fun i => s i * u i) := by
  funext i j
  simp only [ch2RephaseMatrix, ch2Outer, star_mul]
  ring

theorem ch8_physical_after_entry (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    (ch8PhysicalAfter b p E F hE hF).val.entries () = ch8After := by
  change ch2RephaseMatrix (ch2PairSign ()) (ch2Outer (ch2PairAmplitude ())) =
    ch2Outer (ch2Rephase ch2PairSign ch2PairAmplitude ())
  exact ch8_rephase_outer_eq _ _

theorem ch8_physical_port_change (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    ch8PortWeight ((ch8PhysicalBefore b p E F hE hF).val.entries ()) 0 = 49/50 := by
  -- The block is the second chapter's original outer product.
  change ch8PortWeight ch8Before 0 = 49/50
  exact ch8_before_ports.1

theorem ch8_physical_after_port (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    ch8PortWeight ((ch8PhysicalAfter b p E F hE hF).val.entries ()) 0 = 1/50 := by
  rw [ch8_physical_after_entry b p E F hE hF]
  exact ch8_after_ports.1

/-- 正質量で静止古典ラベルを固定した例にも検出確率の変化がある。
    p=0 は入力の古典運動量。検出器の位置・反作用を証明したものではない。 -/
theorem ch8_positive_rest_example (b : ModelParameters) (hm : 0 < b.massParameter) :
    ∃ E F : Vec3, ∃ hE : onFreeMassShell b 0 E, ∃ hF : onFreeMassShell b 0 F,
      E 0 = F 0 ∧ 0 < E 0 ∧ E 1 ≠ F 1 ∧
      (∀ z i, ch2JointProbability (ch8PhysicalAfter b 0 E F hE hF).val z i =
        ch2JointProbability (ch8PhysicalBefore b 0 E F hE hF).val z i) ∧
      ch8PortWeight ((ch8PhysicalBefore b 0 E F hE hF).val.entries ()) 0 = 49/50 ∧
      ch8PortWeight ((ch8PhysicalAfter b 0 E F hE hF).val.entries ()) 0 = 1/50 := by
  obtain ⟨E, F, hE, hF, h0, hp, hd⟩ := ch5_common_positive_shell_exists b hm
  exact ⟨E, F, hE, hF, h0, hp, hd, ch8_physical_direct_unchanged b 0 E F hE hF,
    ch8_physical_port_change b 0 E F hE hF, ch8_physical_after_port b 0 E F hE hF⟩

/-- 位相差が π の時間変位を選ぶと二結果の干渉が反転する。
    第六章の幾何学的時計候補を使う特殊例。 -/
theorem ch8_transverse_port_swap (b : ModelParameters) (T : Vec3) (e k : ℝ)
    (hk : k ≠ 0) :
    ∃ d : Vec3, clockProjection (axis 0) (T+d) = clockProjection (axis 0) T ∧
      ch8PortWeight (ch2RephaseMatrix (fun i => temporalCharacter b
        (ch7BinaryFamily (ch5CommonBranchEnergy e k) (ch5CommonBranchEnergy e (-k)) i) d)
        ch8Before) 0 = 1/50 ∧
      ch8PortWeight (ch2RephaseMatrix (fun i => temporalCharacter b
        (ch7BinaryFamily (ch5CommonBranchEnergy e k) (ch5CommonBranchEnergy e (-k)) i) d)
        ch8Before) 1 = 49/50 := by
  obtain ⟨d, hd, hp⟩ := ch6_fixed_clock_nontrivial_phase b T e k hk
  let E : Fin 2 → Vec3 :=
    ch7BinaryFamily (ch5CommonBranchEnergy e k) (ch5CommonBranchEnergy e (-k))
  let s : TemporalAmplitude (Fin 2) := fun i => temporalCharacter b (E i) d
  let B := ch2RephaseMatrix s ch8Before
  have hs : ∀ i, ‖s i‖ = 1 := fun i => temporalCharacter_norm b (E i) d
  have h01 : B 0 1 = -ch8Before 0 1 := by
    change ch2RephaseMatrix (fun i => temporalCharacter b (E i) d) ch8Before 0 1 = _
    rw [ch7_rephase_relative_entry]
    have h : phase (temporalPhase b (E 0) d - temporalPhase b (E 1) d) = -1 := by
      simpa [E, ch7BinaryFamily] using hp
    rw [h, neg_one_mul]
  have hA : ∀ i j, star (ch8Before j i) = ch8Before i j :=
    ch2_outer_hermitian (ch2PairAmplitude ())
  have hB : ∀ i j, star (B j i) = B i j :=
    ch2_rephaseMatrix_hermitian s ch8Before hA
  have h10 : B 1 0 = -ch8Before 1 0 := by
    calc
      B 1 0 = star (B 0 1) := (hB 1 0).symm
      _ = -ch8Before 1 0 := by rw [h01, star_neg, hA 1 0]
  have hdiag : ch8DiagonalPart B = 1 := by
    unfold ch8DiagonalPart
    change (ch2RephaseMatrix s ch8Before 0 0).re +
      (ch2RephaseMatrix s ch8Before 1 1).re = 1
    rw [ch2_rephaseMatrix_diagonal s ch8Before hs 0,
      ch2_rephaseMatrix_diagonal s ch8Before hs 1]
    exact ch8_before_diagonal
  have hoff : ch8InterferencePart B = -(24/25) := by
    unfold ch8InterferencePart
    rw [h01, h10, Complex.neg_re, Complex.neg_re]
    have h := ch8_before_interference
    unfold ch8InterferencePart at h
    linarith
  refine ⟨d, hd, ?_, ?_⟩
  · change ch8PortWeight B 0 = 1/50
    rw [ch8_port_zero, hdiag, hoff]
    norm_num
  · change ch8PortWeight B 1 = 49/50
    rw [ch8_port_one, hdiag, hoff]
    norm_num

/-- 第七章の相対位相対応が成立する比較模型での出力式。
    ここで p はモードの比較用ラベル。第二章の単一ブロックの古典 p と
    無条件に同一視しない。 -/
theorem ch8_transferred_fringe (b : ModelParameters) (p E : Fin 2 → Vec3)
    (F : Vec3 → Vec3) (hf : Ch7RelativeTransfer p E F)
    (A : Ch2Matrix (Fin 2)) (dx : Vec3) :
    ch8PortWeight (ch2RephaseMatrix (fun i => temporalCharacter b (E i) (F dx)) A) 0 =
      (ch8DiagonalPart A +
        (ch7SpatialCharacter b (p 0-p 1) dx * A 0 1).re +
        (ch7SpatialCharacter b (p 1-p 0) dx * A 1 0).re)/2 := by
  rw [ch8_port_zero]
  unfold ch8DiagonalPart ch8InterferencePart
  have hs : ∀ i, ‖temporalCharacter b (E i) (F dx)‖ = 1 :=
    fun i => temporalCharacter_norm b (E i) (F dx)
  rw [ch2_rephaseMatrix_diagonal _ A hs 0, ch2_rephaseMatrix_diagonal _ A hs 1,
    ch7_relative_matrix_transfer b p E F hf A 0 1 dx,
    ch7_relative_matrix_transfer b p E F hf A 1 0 dx]
  ring

/-- 共通の古典 p への位相対応を全モードに要求すると干渉パターンは変わらない。 -/
theorem ch8_common_momentum_no_fringe_change (b : ModelParameters) (p : Vec3)
    (E : Fin 2 → Vec3) (F : Vec3 → Vec3)
    (hf : Ch7RelativeTransfer (fun _ : Fin 2 => p) E F)
    (A : Ch2Matrix (Fin 2)) (dx : Vec3) (r : Fin 2) :
    ch8PortWeight (ch2RephaseMatrix (fun i => temporalCharacter b (E i) (F dx)) A) r =
      ch8PortWeight A r := by
  rw [ch7_same_momentum_relative_trivial b p E F hf A dx]

/-! ## 8.5　検出ラベルから候補位置分布への押し出し
読出し結果 R を有限の位置ラベル X に対応させる。位置の同定は別条件。
複数の検出結果が同じ位置に割り当てられても確率を正しく加える。 -/

def ch8PushProbability {R X : Type} [Fintype R] (loc : R → X)
    (P : R → ℝ) (x : X) : ℝ := by
  classical
  exact ∑ r, if x = loc r then P r else 0

theorem ch8_push_nonneg {R X : Type} [Fintype R] (loc : R → X)
    (P : R → ℝ) (hP : ∀ r, 0 ≤ P r) (x : X) : 0 ≤ ch8PushProbability loc P x := by
  classical
  unfold ch8PushProbability
  apply Finset.sum_nonneg
  intro r _
  by_cases h : x = loc r <;> simp [h, hP r]

theorem ch8_push_sum {R X : Type} [Fintype R] [Fintype X]
    (loc : R → X) (P : R → ℝ) :
    (∑ x, ch8PushProbability loc P x) = ∑ r, P r := by
  classical
  unfold ch8PushProbability
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp

theorem ch8_position_distribution {Z I R X : Type}
    [Fintype Z] [Fintype I] [Fintype R] [Fintype X]
    (ρ : Ch2HybridState Z I) (c : Z → R → TemporalAmplitude I)
    (hc : ∀ z, Ch8TraceResolution (c z)) (loc : R → X) :
    (∀ x, 0 ≤ ch8PushProbability loc (ch8ReadProbability ρ c) x) ∧
    (∑ x, ch8PushProbability loc (ch8ReadProbability ρ c) x) = 1 := by
  refine ⟨ch8_push_nonneg loc _ (ch8_read_nonneg ρ c), ?_⟩
  rw [ch8_push_sum, ch8_read_normalized ρ c hc]

/-- 異なる検出結果に異なる位置を対応させる場合、各位置の確率を復元できる。 -/
theorem ch8_push_at {R X : Type} [Fintype R] (loc : R → X)
    (hinj : Function.Injective loc) (P : R → ℝ) (r : R) :
    ch8PushProbability loc P (loc r) = P r := by
  classical
  unfold ch8PushProbability
  calc
    _ = ∑ j : R, (if j = r then P j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = r
      · subst j
        simp
      · have hn : loc r ≠ loc j := fun he => h (hinj he.symm)
        simp [h, hn]
    _ = _ := by simp

theorem ch8_push_distinguishes {R X : Type} [Fintype R] (loc : R → X)
    (hinj : Function.Injective loc) (P Q : R → ℝ) (r : R) (h : P r ≠ Q r) :
    ch8PushProbability loc P (loc r) ≠ ch8PushProbability loc Q (loc r) := by
  rw [ch8_push_at loc hinj P r, ch8_push_at loc hinj Q r]
  exact h

/-! ## 8.6　候補位置の分散と古典速度射影の限界
ここで x は検出ラベルに割り当てられた実数座標（例えば一方向の位置）。
入力の古典座標に量子的な非可換演算子を導入していない。 -/

def ch8Mean {R : Type} [Fintype R] (P x : R → ℝ) : ℝ := ∑ r, P r * x r

def ch8Variance {R : Type} [Fintype R] (P x : R → ℝ) : ℝ :=
  ∑ r, P r * (x r - ch8Mean P x)^2

theorem ch8_variance_nonneg {R : Type} [Fintype R] (P x : R → ℝ)
    (hP : ∀ r, 0 ≤ P r) : 0 ≤ ch8Variance P x := by
  unfold ch8Variance
  exact Finset.sum_nonneg (fun r _ => mul_nonneg (hP r) (sq_nonneg _))

theorem ch8_mean_constant {R : Type} [Fintype R] (P : R → ℝ) (x : ℝ)
    (hP : (∑ r, P r) = 1) : ch8Mean P (fun _ => x) = x := by
  unfold ch8Mean
  rw [← Finset.sum_mul, hP, one_mul]

/-- 単に x=x₀+vτ と射影する模型での分散。古典時計の選択とは独立の比較式。 -/
theorem ch8_affine_variance {R : Type} [Fintype R] (P t : R → ℝ) (x₀ v : ℝ)
    (hP : (∑ r, P r) = 1) :
    ch8Variance P (fun r => x₀ + v*t r) = v^2 * ch8Variance P t := by
  have hm : ch8Mean P (fun r => x₀+v*t r) = x₀+v*ch8Mean P t := by
    unfold ch8Mean
    calc
      _ = ∑ r, (P r*x₀ + v*(P r*t r)) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP, one_mul, Finset.mul_sum]
  unfold ch8Variance
  rw [hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem ch8_static_affine_zero {R : Type} [Fintype R] (P t : R → ℝ) (x₀ : ℝ)
    (hP : (∑ r, P r) = 1) : ch8Variance P (fun r => x₀+0*t r) = 0 := by
  rw [ch8_affine_variance P t x₀ 0 hP]
  norm_num

/-- 二つの検出位置の分離 L は較正候補として与える。 -/
def ch8LinePosition (L : ℝ) (r : Fin 2) : ℝ := if r = 0 then 0 else L

theorem ch8_two_position_variance (P : Fin 2 → ℝ) (L : ℝ)
    (hP : P 0 + P 1 = 1) : ch8Variance P (ch8LinePosition L) = P 0 * P 1 * L^2 := by
  have hm : ch8Mean P (ch8LinePosition L) = P 1 * L := by
    norm_num [ch8Mean, ch8LinePosition, Fin.sum_univ_two]
  unfold ch8Variance
  rw [hm, Fin.sum_univ_two]
  norm_num [ch8LinePosition]
  have h : P 0 = 1-P 1 := by linarith
  rw [h]
  ring

theorem ch8_coherent_position_variance (L : ℝ) :
    ch8Variance (ch8PortWeight ch8Before) (ch8LinePosition L) = (49/2500)*L^2 := by
  rw [ch8_two_position_variance]
  · rw [ch8_before_ports.1, ch8_before_ports.2]
    ring
  · rw [ch8_before_ports.1, ch8_before_ports.2]
    norm_num

theorem ch8_incoherent_position_variance (L : ℝ) :
    ch8Variance (ch8PortWeight ch8Incoherent) (ch8LinePosition L) = (1/4)*L^2 := by
  rw [ch8_two_position_variance]
  · rw [ch8_incoherent_ports.1, ch8_incoherent_ports.2]
    ring
  · rw [ch8_incoherent_ports.1, ch8_incoherent_ports.2]
    norm_num

theorem ch8_position_spread_positive (L : ℝ) (hL : L ≠ 0) :
    0 < ch8Variance (ch8PortWeight ch8Before) (ch8LinePosition L) := by
  rw [ch8_coherent_position_variance]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hL)

/-! ## 8.7　物理的な位置測定との接続仕様
有限検出器の位置ラベルを自由に選ぶだけでは位置観測の証明にならない。
実装・較正・保存量・並進共変性を独立に検査する。実装を仮定して結論を
自明化しないため、仕様そのものは証明済みとしない。 -/

/-- 位置観測の候補が実測の位置確率と一致するための仕様。
    actual は独立に指定する実際の装置の位置読出し。
    calibration は装置の幾何学的較正の条件（独立に検証する）。 -/
def Ch8PositionIdentification {S R X : Type} [Fintype R]
    (physical : S → Prop) (calibration : R → X → Prop) (loc : R → X)
    (candidate : S → R → ℝ) (actual : S → X → ℝ) : Prop :=
  (∃ s, physical s) ∧ (∀ r, calibration r (loc r)) ∧
    ∀ s, physical s → ∀ x, actual s x = ch8PushProbability loc (candidate s) x

/-- 時計の読みを保つ物理的操作で同じ入力の位置観測確率が変わるかの検査仕様。
    実際の位置確率 actual と物理的実装 admissible は外部から指定する。 -/
def Ch8FixedClockInterferenceGoal {S X : Type}
    (physical : S → Prop) (read : S → ℝ) (admissible : (S → S) → Prop)
    (actual : S → X → ℝ) : Prop :=
  ∃ U : S → S, admissible U ∧ Ch7KeepsRead read U ∧
    (∀ s, physical s → physical (U s)) ∧
    ∃ s x, physical s ∧ actual (U s) x ≠ actual s x

/-- 独立した位置較正・測定同定が成立した場合に限り、候補の検出確率差が
    実測位置確率差を与える。ここでは同定そのものの成立を主張しない。 -/
theorem ch8_position_difference_of_identification {S R X : Type} [Fintype R]
    (physical : S → Prop) (calibration : R → X → Prop) (loc : R → X)
    (candidate : S → R → ℝ) (actual : S → X → ℝ)
    (hid : Ch8PositionIdentification physical calibration loc candidate actual)
    (hinj : Function.Injective loc) (s t : S) (hs : physical s) (ht : physical t)
    (r : R) (h : candidate s r ≠ candidate t r) : actual s (loc r) ≠ actual t (loc r) := by
  rw [hid.2.2 s hs (loc r), hid.2.2 t ht (loc r)]
  exact ch8_push_distinguishes loc hinj (candidate s) (candidate t) r h

/-- 空間並進で候補位置確率が共変になるかの仕様。
    連続並進は有限の位置集合に閉じるとは限らないため、一般の Vec3 を使う。 -/
def Ch8PositionCovarianceGoal {S : Type}
    (physical : S → Prop) (U : Vec3 → S → S) (P : S → Vec3 → ℝ) : Prop :=
  Ch7TranslationLaw U ∧ ∀ dx s, physical s → physical (U dx s) ∧
    ∀ x, P (U dx s) (x+dx) = P s x

/-- 有限読出し候補についての統合。位置実装の証明ではない。 -/
theorem ch08_interference_certificate (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    (∀ z i, ch2JointProbability (ch8PhysicalAfter b p E F hE hF).val z i =
      ch2JointProbability (ch8PhysicalBefore b p E F hE hF).val z i) ∧
    (∀ read : (Unit → Fin 2 → ℝ) → ℝ,
      Ch7KeepsRead (fun ρ : Ch2HybridState Unit (Fin 2) => read (ch2JointProbability ρ))
        (ch2RephaseState ch2PairSign ch2_pairSign_norm)) ∧
    Ch8TraceResolution (ch6BinaryKet (ch6ClockScale (Fin 2))) ∧
    ch8PortWeight ((ch8PhysicalBefore b p E F hE hF).val.entries ()) 0 = 49/50 ∧
    ch8PortWeight ((ch8PhysicalAfter b p E F hE hF).val.entries ()) 0 = 1/50 ∧
    (∀ L : ℝ, L ≠ 0 → 0 < ch8Variance (ch8PortWeight ch8Before) (ch8LinePosition L)) := by
  exact ⟨ch8_physical_direct_unchanged b p E F hE hF, ch8_sign_read_fixed,
    ch8_binary_resolution, ch8_physical_port_change b p E F hE hF,
    ch8_physical_after_port b p E F hE hF, ch8_position_spread_positive⟩

/-! ## 8.8　公理依存監査
以下は検査命令であり実行結果ではない。構成条件は定義・型・引数にも現れる。 -/

#print axioms ch8_effect_pure
#print axioms ch8_resolution_pure
#print axioms ch8_effect_mix
#print axioms ch8_joint_read_marginal
#print axioms ch8_read_normalized
#print axioms ch8_read_bounds
#print axioms ch8_port_zero
#print axioms ch8_port_one
#print axioms ch8_port_nonneg
#print axioms ch8_port_sum
#print axioms ch8_binary_resolution
#print axioms ch8_binary_effect_eq_port
#print axioms ch8_detector_born
#print axioms ch8_binary_detector_weight
#print axioms ch8_port_distinguishes
#print axioms ch8_diagonal_no_fringe
#print axioms ch8_before_ports
#print axioms ch8_after_ports
#print axioms ch8_incoherent_ports
#print axioms ch8_incoherent_offdiag
#print axioms ch8_physical_direct_unchanged
#print axioms ch8_sign_read_fixed
#print axioms ch8_positive_rest_example
#print axioms ch8_transverse_port_swap
#print axioms ch8_transferred_fringe
#print axioms ch8_common_momentum_no_fringe_change
#print axioms ch8_position_distribution
#print axioms ch8_push_distinguishes
#print axioms ch8_position_difference_of_identification
#print axioms ch8_affine_variance
#print axioms ch8_static_affine_zero
#print axioms ch8_coherent_position_variance
#print axioms ch8_incoherent_position_variance
#print axioms ch08_interference_certificate

end TemporalReconstruction
