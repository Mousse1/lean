module

public import PhaseSpace.Ch18_OperationalEquivalence

/-!
# 第二十二章　有限模型における観測的識別可能性と位置較正後の位相自由度

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第十八章までを継承する。第十九〜二十一章は依存関係に含めない。

方針：不確定性の物理的帰属先を空間・時間の一方に固定しない。
位置の較正 loc は状態・位相・確率とは独立に固定するデータとする。
実際の検出器の距離や較正手順の物理的妥当性は別課題である。
* 分離された全位置の Born 確率を全規格化入力で保存する行列を分類する。
* 位置だけでは対角の単位位相が残る。対角制約・保存量もそれを消さない。
* 固定した二種類の干渉読出しを追加し、密度行列の識別可能性を調べる。
* 非零コヒーレンスで結ばれた成分間では相対位相が制限される。
* 並進との作用の一致と、並進後の位置確率だけの一致は区別する。
* 第十八章の再ラベル同値性を比較する。観測量の同時移送は物理同定ではない。

この章は有限の比較表現上の検査。実空間の位置演算子、運動量、時計、
時間的な変位の写像 F、状態の写像 W の存在や独立較正を導出しない。
また、位置が測定前から一点に存在することを仮定も証明もしない。
実行：lake build +PhaseSpace.Ch22_ObservationalIdentifiability
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 22.1　独立に固定された有限位置の読出し -/

/-- loc は固定した比較較正。ここでの座標の意味は物理的に別途検査する。 -/
def ch22PositionWeight {I X : Type} [Fintype I] (loc : I → X)
    (u : TemporalAmplitude I) (x : X) : ℝ :=
  ch8PushProbability loc (bornWeight u) x

def Ch22PositionSame {I X : Type} [Fintype I] (loc : I → X)
    (u v : TemporalAmplitude I) : Prop :=
  ∀ x, ch22PositionWeight loc u x = ch22PositionWeight loc v x

theorem ch22_position_same_iff {I X : Type} [Fintype I] (loc : I → X)
    (hi : Function.Injective loc) (u v : TemporalAmplitude I) :
    Ch22PositionSame loc u v ↔ ∀ i, bornWeight u i = bornWeight v i := by
  constructor
  · intro h i
    have he := h (loc i)
    unfold ch22PositionWeight at he
    rwa [ch8_push_at loc hi (bornWeight u) i, ch8_push_at loc hi (bornWeight v) i] at he
  · intro h x
    unfold ch22PositionWeight
    rw [show bornWeight u = bornWeight v from funext h]

/-- 確率分布全体が一致する限り、較正した位置から作る任意の対角期待値も同じ。 -/
theorem ch22_diagonal_mean_same {I : Type} [Fintype I] (q : I → ℝ)
    (u v : TemporalAmplitude I) (h : ∀ i, bornWeight u i = bornWeight v i) :
    ch5Expectation q u = ch5Expectation q v := by
  rw [ch5_expectation_formula q u, ch5_expectation_formula q v]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

/-! ## 22.2　位置確率を保存する線形行列の必要十分条件
全規格化入力に対して、較正 loc を固定したまま位置確率を保つ。
基底状態を準備可能とする比較クラスでの分類。制約部分空間しか準備できない
場合は、その部分空間の上で別途分類する必要がある。 -/

def Ch22PositionBlind {I X : Type} [Fintype I] (loc : I → X)
    (A : Ch2Matrix I) : Prop :=
  ∀ u, IsNormalized u → Ch22PositionSame loc (ch5Apply A u) u

def Ch22UnitDiagonal {I : Type} (A : Ch2Matrix I) : Prop :=
  (∀ i j, i ≠ j → A i j = 0) ∧ ∀ i, ‖A i i‖ = 1

def ch22PhaseAction {I : Type} (g : I → ℂ) (u : TemporalAmplitude I) :
    TemporalAmplitude I := fun i => g i * u i

theorem ch22_diagonal_apply {I : Type} [Fintype I] (A : Ch2Matrix I)
    (h : ∀ i j, i ≠ j → A i j = 0) (u : TemporalAmplitude I) :
    ch5Apply A u = ch22PhaseAction (fun i => A i i) u := by
  classical
  funext i
  unfold ch5Apply ch22PhaseAction
  calc
    _ = ∑ j : I, if j = i then A i i * u i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp
      · rw [h i j (Ne.symm hj)]
        simp [hj]
    _ = _ := by simp

theorem ch22_phase_born {I : Type} (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1)
    (u : TemporalAmplitude I) (i : I) : bornWeight (ch22PhaseAction g u) i = bornWeight u i := by
  simp [bornWeight, ch22PhaseAction, norm_mul, hg]

theorem ch22_phase_position {I X : Type} [Fintype I] (loc : I → X)
    (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1) (u : TemporalAmplitude I) :
    Ch22PositionSame loc (ch22PhaseAction g u) u := by
  intro x
  unfold ch22PositionWeight
  rw [show bornWeight (ch22PhaseAction g u) = bornWeight u from
    funext (ch22_phase_born g hg u)]

/-- 位置を分離する較正の下では、全規格化入力の位置確率保存は
    対角単位位相であることと同値。ユニタリ性を先に仮定していない。 -/
theorem ch22_position_iff_diagonal {I X : Type} [Fintype I] (loc : I → X)
    (hi : Function.Injective loc) (A : Ch2Matrix I) :
    Ch22PositionBlind loc A ↔ Ch22UnitDiagonal A := by
  classical
  constructor
  · intro h
    have hb (i j : I) : ‖A i j‖^2 = bornWeight (basisAmplitude j) i := by
      have he := (ch22_position_same_iff loc hi _ _).mp
        (h (basisAmplitude j) (basisAmplitude_normalized j)) i
      change ‖ch5Apply A (basisAmplitude j) i‖^2 = bornWeight (basisAmplitude j) i at he
      rwa [ch5_apply_basis] at he
    constructor
    · intro i j hij
      have he : ‖A i j‖^2 = 0 := by
        simpa [bornWeight, basisAmplitude, hij] using hb i j
      by_contra hn
      have hp := norm_pos_iff.mpr hn
      nlinarith [mul_pos hp hp]
    · intro i
      have he : ‖A i i‖^2 = 1 := by
        simpa [bornWeight, basisAmplitude] using hb i i
      have hz : (‖A i i‖-1)*(‖A i i‖+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with h0 | h1
      · linarith
      · linarith [norm_nonneg (A i i)]
  · intro h u _
    rw [ch22_diagonal_apply A h.1]
    exact ch22_phase_position loc _ h.2 u

/-! ## 22.3　対角制約・保存量と位相自由度 -/

theorem ch22_phase_inner {I : Type} [Fintype I] (g : I → ℂ)
    (hg : ∀ i, ‖g i‖ = 1) : Ch5InnerPreserving (ch22PhaseAction g) := by
  intro u v
  unfold temporalInner
  apply Finset.sum_congr rfl
  intro i _
  have hs : g i * star (g i) = 1 := by
    rw [ch2_mul_star_self, hg i]
    norm_num
  simp only [ch22PhaseAction, star_mul]
  calc
    _ = (g i * star (g i)) * (star (u i) * v i) := by ring
    _ = _ := by rw [hs, one_mul]

theorem ch22_phase_commutes_charge {I : Type} (g : I → ℂ) (q : I → ℝ)
    (u : TemporalAmplitude I) :
    ch5DiagonalAction q (ch22PhaseAction g u) = ch22PhaseAction g (ch5DiagonalAction q u) := by
  funext i
  unfold ch5DiagonalAction ch22PhaseAction
  ring

theorem ch22_phase_preserves_kernel {I : Type} (g : I → ℂ) (C : I → ℝ)
    (u : TemporalAmplitude I) (hu : ch5DiagonalAction C u = 0) :
    ch5DiagonalAction C (ch22PhaseAction g u) = 0 := by
  rw [ch22_phase_commutes_charge, hu]
  funext i
  simp [ch22PhaseAction]

theorem ch22_phase_charge {I : Type} [Fintype I] (g : I → ℂ)
    (hg : ∀ i, ‖g i‖ = 1) (q : I → ℝ) (u : TemporalAmplitude I) :
    ch5Expectation q (ch22PhaseAction g u) = ch5Expectation q u :=
  ch22_diagonal_mean_same q _ _ (ch22_phase_born g hg u)

/-- 同一較正、同一位置確率、異なる固定干渉確率の具体例。 -/
theorem ch22_position_not_fringe {X : Type} (loc : Fin 2 → X) :
    Ch22PositionSame loc (ch2PairAmplitude ()) (ch9Z (ch2PairAmplitude ())) ∧
    ch8PortWeight (ch2Outer (ch2PairAmplitude ())) 0 = 49/50 ∧
    ch8PortWeight (ch2Outer (ch9Z (ch2PairAmplitude ()))) 0 = 1/50 := by
  refine ⟨?_, ch8_before_ports.1, ?_⟩
  · intro x
    unfold ch22PositionWeight
    rw [show bornWeight (ch9Z (ch2PairAmplitude ())) = bornWeight (ch2PairAmplitude ()) from
      funext (ch9_z_mode_fixed (ch2PairAmplitude ()))]
  · rw [(ch9_z_port_swap (ch2PairAmplitude ())).1]
    exact ch8_before_ports.2

/-! ## 22.4　固定干渉読出しによる有限密度行列の識別
各 i≠j の二次元部分空間の圧縮を測定する。実・虚の二つの干渉ポートの
効果は、既存の第八章の二結果効果を用いる。圧縮の重みは全体での
非規格化分岐重みであり、圧縮後に規格化してしまわない。
二つのポートの他に部分空間外の結果が必要。物理的実装は未決。 -/

def ch22PairIndex {I : Type} (i j : I) (r : Fin 2) : I :=
  if r = 0 then i else j

def ch22PairBlock {I : Type} (A : Ch2Matrix I) (i j : I) : Ch2Matrix (Fin 2) :=
  fun r s => A (ch22PairIndex i j r) (ch22PairIndex i j s)

/-- 位相較正した第二のポート：先に diag(-i,1) を作用させる。 -/
def ch22QuarterPhase (r : Fin 2) : ℂ := if r = 0 then -Complex.I else 1

def ch22RealRead {I : Type} (A : Ch2Matrix I) (i j : I) : ℝ :=
  ch8PortWeight (ch22PairBlock A i j) 0

def ch22ImagRead {I : Type} (A : Ch2Matrix I) (i j : I) : ℝ :=
  ch8PortWeight (ch2RephaseMatrix ch22QuarterPhase (ch22PairBlock A i j)) 0

theorem ch22_real_read_formula {I : Type} (A : Ch2Matrix I) (i j : I) :
    ch22RealRead A i j = ((A i i).re + (A j j).re + (A i j).re + (A j i).re)/2 := by
  unfold ch22RealRead
  rw [ch8_port_zero]
  norm_num [ch8DiagonalPart, ch8InterferencePart, ch22PairBlock, ch22PairIndex] <;> ring

theorem ch22_imag_read_formula {I : Type} (A : Ch2Matrix I) (i j : I) :
    ch22ImagRead A i j = ((A i i).re + (A j j).re + (A i j).im - (A j i).im)/2 := by
  unfold ch22ImagRead
  rw [ch8_port_zero]
  norm_num [ch8DiagonalPart, ch8InterferencePart, ch2RephaseMatrix, ch22QuarterPhase,
    ch22PairBlock, ch22PairIndex, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im] <;> ring

theorem ch22_hermitian_parts {I : Type} (A : Ch2Matrix I)
    (hA : Ch14Hermitian A) (i j : I) :
    (A j i).re = (A i j).re ∧ (A j i).im = -(A i j).im := by
  have he := hA j i
  constructor
  · have hr := congrArg Complex.re he
    simpa [Complex.star_def] using hr.symm
  · have hm := congrArg Complex.im he
    simpa [Complex.star_def] using hm.symm

theorem ch22_pair_identified {I : Type} (A B : Ch2Matrix I)
    (hA : Ch14Hermitian A) (hB : Ch14Hermitian B) (i j : I)
    (hii : (A i i).re = (B i i).re) (hjj : (A j j).re = (B j j).re)
    (hr : ch22RealRead A i j = ch22RealRead B i j)
    (hm : ch22ImagRead A i j = ch22ImagRead B i j) : A i j = B i j := by
  rw [ch22_real_read_formula A i j, ch22_real_read_formula B i j] at hr
  rw [ch22_imag_read_formula A i j, ch22_imag_read_formula B i j] at hm
  have ha := ch22_hermitian_parts A hA i j
  have hb := ch22_hermitian_parts B hB i j
  apply Complex.ext
  · linarith [ha.1, hb.1]
  · linarith [ha.2, hb.2]

/-- 測定族が固定されているという意味での識別可能性。
    密度行列の一致を結論とし、観測の一致を定義として入力しない。 -/
def Ch22SameFixedReads {I : Type} (A B : Ch2Matrix I) : Prop :=
  (∀ i, (A i i).re = (B i i).re) ∧
  (∀ i j, i ≠ j → ch22RealRead A i j = ch22RealRead B i j ∧
    ch22ImagRead A i j = ch22ImagRead B i j)

theorem ch22_tomography_iff {I : Type} (A B : Ch2Matrix I)
    (hA : Ch14Hermitian A) (hB : Ch14Hermitian B) :
    Ch22SameFixedReads A B ↔ A = B := by
  constructor
  · intro h
    funext i j
    by_cases hij : i = j
    · subst j
      have ha := (ch22_hermitian_parts A hA i i).2
      have hb := (ch22_hermitian_parts B hB i i).2
      apply Complex.ext
      · exact h.1 i
      · linarith
    · exact ch22_pair_identified A B hA hB i j (h.1 i) (h.1 j)
        (h.2 i j hij).1 (h.2 i j hij).2
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-! ## 22.5　どの相対位相が観測によって固定されるか -/

/-- コヒーレンス Aij が非零で、対角重みと二つの干渉読出しが同じなら
    その二成分間の位相は等しい。Aij=0 ならこの推論はできない。 -/
theorem ch22_phase_edge_locked {I : Type} (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1)
    (A : Ch2Matrix I) (hA : Ch14Hermitian A) (i j : I) (hn : A i j ≠ 0)
    (hr : ch22RealRead (ch2RephaseMatrix g A) i j = ch22RealRead A i j)
    (hm : ch22ImagRead (ch2RephaseMatrix g A) i j = ch22ImagRead A i j) : g i = g j := by
  have hB : Ch14Hermitian (ch2RephaseMatrix g A) := ch2_rephaseMatrix_hermitian g A hA
  have he := ch22_pair_identified (ch2RephaseMatrix g A) A hB hA i j
    (congrArg Complex.re (ch2_rephaseMatrix_diagonal g A hg i))
    (congrArg Complex.re (ch2_rephaseMatrix_diagonal g A hg j)) hr hm
  change g i * A i j * star (g j) = A i j at he
  have hz : (g i * star (g j)-1) * A i j = 0 := by linear_combination he
  have hp : g i * star (g j) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  have hu : g j * star (g j) = 1 := by
    rw [ch2_mul_star_self, hg j]
    norm_num
  calc
    g i = g i * (g j * star (g j)) := by rw [hu, mul_one]
    _ = (g i * star (g j)) * g j := by ring
    _ = g j := by rw [hp, one_mul]

/-- 一つの参照成分 r と全成分とのコヒーレンスが非零で、固定干渉が
    一致すれば、残るのは全体位相だけ。全コヒーレンスが必要なのではなく、
    この星型の観測グラフが一つの十分条件である。 -/
theorem ch22_phase_global_of_reference {I : Type} (g : I → ℂ)
    (hg : ∀ i, ‖g i‖ = 1) (A : Ch2Matrix I) (hA : Ch14Hermitian A) (r : I)
    (hn : ∀ i, i ≠ r → A i r ≠ 0)
    (h : ∀ i, i ≠ r →
      ch22RealRead (ch2RephaseMatrix g A) i r = ch22RealRead A i r ∧
      ch22ImagRead (ch2RephaseMatrix g A) i r = ch22ImagRead A i r) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, g i = c := by
  refine ⟨g r, hg r, ?_⟩
  intro i
  by_cases hi : i = r
  · rw [hi]
  · exact ch22_phase_edge_locked g hg A hA i r (hn i hi) (h i hi).1 (h i hi).2

/-- 全体位相は任意の密度行列を変えない。 -/
theorem ch22_global_phase_matrix {I : Type} (g : I → ℂ) (A : Ch2Matrix I)
    (c : ℂ) (hc : ‖c‖ = 1) (hg : ∀ i, g i = c) : ch2RephaseMatrix g A = A := by
  have hu : c * star c = 1 := by
    rw [ch2_mul_star_self, hc]
    norm_num
  funext i j
  unfold ch2RephaseMatrix
  rw [hg i, hg j]
  calc
    _ = (c * star c) * A i j := by ring
    _ = _ := by rw [hu, one_mul]

/-- 固定された全ペアの読出しが一致する位相の完全な特徴づけ。
    非零コヒーレンスで結ばれた各成分内で位相が一致すれば十分。
    異なる連結成分間の位相は、この一つの状態の観測からは決まらない。 -/
theorem ch22_phase_reads_iff_edges {I : Type} (g : I → ℂ)
    (hg : ∀ i, ‖g i‖ = 1) (A : Ch2Matrix I) (hA : Ch14Hermitian A) :
    Ch22SameFixedReads (ch2RephaseMatrix g A) A ↔
      (∀ i j, A i j ≠ 0 → g i = g j) := by
  constructor
  · intro h i j hn
    by_cases hij : i = j
    · rw [hij]
    · exact ch22_phase_edge_locked g hg A hA i j hn
        (h.2 i j hij).1 (h.2 i j hij).2
  · intro h
    have he : ch2RephaseMatrix g A = A := by
      funext i j
      by_cases hn : A i j = 0
      · simp [ch2RephaseMatrix, hn]
      · have hu : g j * star (g j) = 1 := by
          rw [ch2_mul_star_self, hg j]
          norm_num
        unfold ch2RephaseMatrix
        rw [h i j hn]
        calc
          _ = (g j * star (g j)) * A i j := by ring
          _ = _ := by rw [hu, one_mul]
    rw [he]
    exact (ch22_tomography_iff A A hA hA).mpr rfl

/-! ## 22.6　固定並進と位置確率の区別
σ は既存の有限巡回並進等を表す添字写像。作用の交換関係を
独立に固定する場合と、並進後の位置確率だけを見る場合を区別する。 -/

theorem ch22_phase_pull_iff {I : Type} (g : I → ℂ) (σ : I → I) :
    (∀ u : TemporalAmplitude I, ch9Pull σ (ch22PhaseAction g u) =
      ch22PhaseAction g (ch9Pull σ u)) ↔ ∀ i, g (σ i) = g i := by
  constructor
  · intro h i
    have he := congrFun (h (fun _ => 1)) i
    simpa [ch9Pull, ch22PhaseAction] using he
  · intro h u
    funext i
    simp [ch9Pull, ch22PhaseAction, h i]

/-- 位置を読み出すだけなら、任意の添字置換後にも位相は見えない。
    作用の intertwining を要求する方が強い。 -/
theorem ch22_pull_position_blind {I X : Type} [Fintype I] (loc : I → X)
    (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1) (σ : I → I) (u : TemporalAmplitude I) :
    Ch22PositionSame loc (ch9Pull σ (ch22PhaseAction g u)) (ch9Pull σ u) := by
  intro x
  unfold ch22PositionWeight
  have he : bornWeight (ch9Pull σ (ch22PhaseAction g u)) = bornWeight (ch9Pull σ u) := by
    funext i
    change bornWeight (ch22PhaseAction g u) (σ i) = bornWeight u (σ i)
    exact ch22_phase_born g hg u (σ i)
  rw [he]

/-- 固定された複数並進について、任意の二点を一回の作用族で結べる場合。
    より一般の生成元と有限経路による連結性へ拡張可能。 -/
theorem ch22_phase_global_of_transitive {I J : Type} (g : I → ℂ)
    (σ : J → I → I) (h : ∀ a u, ch9Pull (σ a) (ch22PhaseAction g u) =
      ch22PhaseAction g (ch9Pull (σ a) u)) (ht : ∀ i j, ∃ a, σ a i = j) :
    ∀ i j, g i = g j := by
  intro i j
  obtain ⟨a, ha⟩ := ht i j
  have he := (ch22_phase_pull_iff g (σ a)).mp (h a) i
  rw [ha] at he
  exact he.symm

/-! ## 22.7　観測同値性の範囲
第十八章の定理を用い、状態の添字と操作を同時移送した場合の
全有限適応実験の一致を確認する。固定済みの物理的検出器まで同時に
変更してよいという主張ではない。 -/

theorem ch22_relabel_history {I J M R : Type} [Fintype I] [Fintype J] [Fintype R]
    (e : I ≃ J) (K : M → R → Ch2Matrix I) (policy : List R → M)
    (payoff : List R → ℝ) (n : ℕ) (A : Ch2Matrix I) :
    ch18TreeWeight (ch18SingleStep (fun m r => ch17Matrix e (K m r)))
      policy payoff n [] (ch17Matrix e A) =
    ch18TreeWeight (ch18SingleStep K) policy payoff n [] A :=
  ch18_tree_match _ _ _ (ch18_relabel_single_match e K) policy payoff n [] A

/-! ## 22.8　限定と監査
loc の単射性は有限検出器を区別できるという条件。実距離の物理較正ではない。
完全な基底準備、干渉ポート、任意のペアの測定が保存則の下で実現できるかは未決。
二モード間の位相感応操作は異なる全共役量を結ぶ場合には一般に許されない。
独立に選んだ F, W, 実位置・実時計・物理相互作用を同時に満たす存在定理は扱わない。
-/

#print axioms ch22_position_same_iff
#print axioms ch22_position_iff_diagonal
#print axioms ch22_phase_inner
#print axioms ch22_phase_preserves_kernel
#print axioms ch22_phase_charge
#print axioms ch22_position_not_fringe
#print axioms ch22_real_read_formula
#print axioms ch22_imag_read_formula
#print axioms ch22_pair_identified
#print axioms ch22_tomography_iff
#print axioms ch22_phase_edge_locked
#print axioms ch22_phase_global_of_reference
#print axioms ch22_global_phase_matrix
#print axioms ch22_phase_reads_iff_edges
#print axioms ch22_phase_pull_iff
#print axioms ch22_pull_position_blind
#print axioms ch22_phase_global_of_transitive
#print axioms ch22_relabel_history

end TemporalReconstruction
