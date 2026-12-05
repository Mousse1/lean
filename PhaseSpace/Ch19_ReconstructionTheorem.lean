module

public import PhaseSpace.Ch18_OperationalEquivalence

/-!
# 第六部　必要性・同値性・再構成定理
# 第十九章（終章）　十二次元相空間からの量子力学の再構成定理

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第一〜十八章を継承する。独自公理を追加しない。

* 質量殻に対応する対角制約の核への支持と、正性・Hermitian性を区別する。
* 選択則を満たす有限 Kraus 分岐は許容支持を保ち、完全な非選択操作は
  全保存量の同時固有値セクターの重みを保つ。
* 同じ物理状態・操作・時計・観測較正を使う条件付き有限再構成定理。
  非規格化物理状態を許し、正確な準備の全射性と物理的条件付き更新を要求する。
* 一つの許容二チャネルで自由位相・モード/干渉測定・交換相関の共存を検査。
  比較状態は時間側の有限振幅であり、物理的位置・運動量や時計の実装ではない。
* 既存の有限量子代数との観測同値性、次元障害、再ラベル反例を統合する。

T01〜T12 / A01〜A15 の全物理的主張が成立したとは結論しない。
複素振幅、Born重み、有限内積、許容操作の条件は入力である。
実際の空間観測代数、連続極限、時計の物理的較正、場の局所性・安定性、
スピン統計、熱力学的時間の矢、追加時間の実在は別の未決課題。

実行：lake build +PhaseSpace.Ch19_ReconstructionTheorem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 19.1　許容支持と保存則を同じ分岐で検査する -/

def Ch19Supported {I : Type} (C : I → ℝ) (A : Ch2Matrix I) : Prop :=
  ∀ i j, C i ≠ 0 ∨ C j ≠ 0 → A i j = 0

/-- 非規格化状態と零分岐を含む。準備状態に限り別途 trace=1 を課す。 -/
def Ch19Cone {I : Type} [Fintype I] (C : I → ℝ) (A : Ch2Matrix I) : Prop :=
  Ch14Positive A ∧ Ch14Hermitian A ∧ Ch19Supported C A

theorem ch19_outer_supported {I : Type} (C : I → ℝ) (u : TemporalAmplitude I)
    (hu : ∀ i, C i ≠ 0 → u i = 0) : Ch19Supported C (ch2Outer u) := by
  intro i j h
  rcases h with hi | hj
  · simp [ch2Outer, hu i hi]
  · simp [ch2Outer, hu j hj]

theorem ch19_outer_cone {I : Type} [Fintype I] (C : I → ℝ) (u : TemporalAmplitude I)
    (hu : ∀ i, C i ≠ 0 → u i = 0) : Ch19Cone C (ch2Outer u) :=
  ⟨ch2_outer_positive u, ch2_outer_hermitian u, ch19_outer_supported C u hu⟩

theorem ch19_scale_supported {I : Type} (C : I → ℝ) (s : ℝ) (A : Ch2Matrix I)
    (hA : Ch19Supported C A) : Ch19Supported C (ch14ScaleMatrix s A) := by
  intro i j h
  simp [ch14ScaleMatrix, hA i j h]

theorem ch19_sandwich_supported {I : Type} [Fintype I]
    (C : I → ℝ) (K A : Ch2Matrix I) (hK : Ch5Selection C K)
    (hA : Ch19Supported C A) : Ch19Supported C (ch14Sandwich K A) := by
  intro i j h
  unfold ch14Sandwich
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  rcases h with hi | hj
  · by_cases hk : C k = 0
    · have hn : C i ≠ C k := by simpa only [hk] using hi
      simp [hK i k hn]
    · simp [hA k l (Or.inl hk)]
  · by_cases hl : C l = 0
    · have hn : C j ≠ C l := by simpa only [hl] using hj
      simp [hK j l hn]
    · simp [hA k l (Or.inr hl)]

theorem ch19_sandwich_cone {I : Type} [Fintype I] (C : I → ℝ)
    (K A : Ch2Matrix I) (hK : Ch5Selection C K) (hA : Ch19Cone C A) :
    Ch19Cone C (ch14Sandwich K A) :=
  ⟨ch14_sandwich_positive K A hA.1, ch14_sandwich_hermitian K A hA.2.1,
    ch19_sandwich_supported C K A hK hA.2.2⟩

theorem ch19_kraus_cone {I L : Type} [Fintype I] [Fintype L]
    (C : I → ℝ) (K : L → Ch2Matrix I) (A : Ch2Matrix I)
    (hK : ∀ l, Ch5Selection C (K l)) (hA : Ch19Cone C A) :
    Ch19Cone C (ch14Nonselective K A) := by
  refine ⟨ch14_nonselective_positive K A hA.1,
    ch14_nonselective_hermitian K A hA.2.1, ?_⟩
  intro i j h
  unfold ch14Nonselective
  apply Finset.sum_eq_zero
  intro l _
  exact ch19_sandwich_supported C (K l) A (hK l) hA.2.2 i j h

/-- 一つの同時固有値セクターを trace で抽出するための行フィルタ。
    行のみのフィルタであり、それ自体を密度行列と解釈しない。 -/
def ch19SectorRows {I Q : Type} (q : I → Q) (c : Q) (A : Ch2Matrix I) : Ch2Matrix I := by
  classical
  exact fun i j => if q i = c then A i j else 0

def Ch19LabelSelection {I Q : Type} (q : I → Q) (K : Ch2Matrix I) : Prop :=
  ∀ i j, q i ≠ q j → K i j = 0

theorem ch19_vector_selection {I : Type} (q : I → Vec3) (K : Ch2Matrix I)
    (h : ∀ a : Fin 3, Ch5Selection (fun i => q i a) K) : Ch19LabelSelection q K := by
  intro i j hij
  exact ch5_vector_selection q K h i j hij

theorem ch19_sector_sandwich {I Q : Type} [Fintype I] (q : I → Q) (c : Q)
    (K A : Ch2Matrix I) (hK : Ch19LabelSelection q K) :
    ch14Sandwich K (ch19SectorRows q c A) = ch19SectorRows q c (ch14Sandwich K A) := by
  classical
  funext i j
  by_cases hi : q i = c
  · rw [show ch19SectorRows q c (ch14Sandwich K A) i j = ch14Sandwich K A i j by
          simp [ch19SectorRows, hi]]
    unfold ch14Sandwich
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hk : q k = c
    · simp [ch19SectorRows, hk]
    · have hz : K i k = 0 := hK i k (fun he => hk (he.symm.trans hi))
      simp [hz]
  · rw [show ch19SectorRows q c (ch14Sandwich K A) i j = 0 by
          simp [ch19SectorRows, hi]]
    unfold ch14Sandwich
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    by_cases hk : q k = c
    · have hz : K i k = 0 := hK i k (fun he => hi (he.trans hk))
      simp [hz]
    · simp [ch19SectorRows, hk]

/-- 全結果を合計したセクター重みは変わらない。選択結果単独での保存は要求しない。 -/
theorem ch19_sector_weight_preserved {I Q R : Type} [Fintype I] [Fintype R]
    (q : I → Q) (c : Q) (K : R → Ch2Matrix I) (A : Ch2Matrix I)
    (hK : Ch14Complete K) (hsel : ∀ r, Ch19LabelSelection q (K r)) :
    (∑ r, ch2Trace (ch19SectorRows q c (ch14Sandwich (K r) A))) =
      ch2Trace (ch19SectorRows q c A) := by
  calc
    _ = ∑ r, ch14MixedProbability K r (ch19SectorRows q c A) := by
      apply Finset.sum_congr rfl
      intro r _
      unfold ch14MixedProbability
      rw [ch19_sector_sandwich q c (K r) A (hsel r)]
    _ = _ := ch14_mixed_probability_sum K hK _

/-! ## 19.2　自由発展・測定・制約を同じ操作集合に入れる -/

theorem ch19_free_selection {I : Type} (b : ModelParameters) (e q : I → ℝ) (τ : ℝ) :
    Ch5Selection q (ch18FreeMatrix b e τ) := by
  classical
  intro i j h
  have hij : i ≠ j := fun he => h (congrArg q he)
  simp [ch18FreeMatrix, hij]

theorem ch19_combined_selection {I M R : Type} [DecidableEq R]
    (b : ModelParameters) (e q : I → ℝ) (r0 : R) (K : M → R → Ch2Matrix I)
    (hK : ∀ m r, Ch5Selection q (K m r)) (m : ℝ ⊕ M) (r : R) :
    Ch5Selection q (ch18CombinedK b e r0 K m r) := by
  cases m with
  | inr m => exact hK m r
  | inl τ =>
    by_cases hr : r = r0
    · simpa [ch18CombinedK, hr] using ch19_free_selection b e q τ
    · intro i j _
      simp [ch18CombinedK, hr]

theorem ch19_run_cone {I M R : Type} [Fintype I]
    (C : I → ℝ) (K : M → R → Ch2Matrix I)
    (hK : ∀ m r, Ch5Selection C (K m r)) (policy : List R → M)
    (past history : List R) (A : Ch2Matrix I) (hA : Ch19Cone C A) :
    Ch19Cone C (ch18Run (ch18SingleStep K) policy past history A) := by
  induction history generalizing past A with
  | nil => exact hA
  | cons r rs ih =>
    simp only [ch18Run]
    exact ih (r::past) _ (ch19_sandwich_cone C (K (policy past) r) A (hK _ _) hA)

theorem ch19_normalize_cone {I : Type} [Fintype I] (C : I → ℝ)
    (A : Ch2Matrix I) (hA : Ch19Cone C A) (ht : 0 < ch2Trace A) :
    Ch19Cone C (ch18Normalize A) ∧ Ch18Density (ch18Normalize A) := by
  have hd := ch18_normalize_density A hA.1 hA.2.1 ht
  refine ⟨⟨hd.1, hd.2.1, ?_⟩, hd⟩
  exact ch19_scale_supported C _ A hA.2.2

/-! ## 19.3　同一物理模型についての再構成条件
データと検証条件を分け、物理的同定の存在は主張しない。
C=0 と実際の許容質量殻の一致、e の物理時計生成子としての同定は入力条件。
正規化された準備だけに較正を要求する。零分岐を含む非規格化状態は許容する。
時計比較値は repr だけの関数とは限らない（絶対時刻の情報を失うことがある）。 -/

structure Ch19Model (S I M R : Type) where
  b : ModelParameters
  C : I → ℝ
  shell : I → Prop
  totalCharge : I → Vec3
  spectrum : I → ℝ
  clockEnergy : I → ℝ
  clockComplement : I → ℝ
  clockTotal : ℝ
  referenceResult : R
  K : M → R → Ch2Matrix I
  physical : S → Prop
  repr : S → Ch2Matrix I
  weight : S → ℝ
  actual : (ℝ ⊕ M) → R → S → S
  normalize : S → S
  clock : S → ℝ
  compareClock : S → ℝ
  actualX : S → R → ℝ
  actualP : S → R → ℝ
  xSetting : M
  pSetting : M

def ch19Step {S I M R : Type} [Fintype I] [DecidableEq R]
    (D : Ch19Model S I M R) : Ch18Step I (ℝ ⊕ M) R :=
  ch18SingleStep (ch18CombinedK D.b D.spectrum D.referenceResult D.K)

def Ch19Prepared {S I M R : Type} (D : Ch19Model S I M R) (s : S) : Prop :=
  D.physical s ∧ D.weight s = 1

/-- 比較確率は同じ実験の操作に結びつける。別々の模型の存在だけでは足りない。 -/
structure Ch19Conditions {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) : Prop where
  operational : Ch18PhysicalGoal D.physical D.repr (Ch19Cone D.C) D.actual D.weight (ch19Step D)
  complete : ∀ m, Ch14Complete (D.K m)
  supportSelection : ∀ m r, Ch5Selection D.C (D.K m r)
  chargeSelection : ∀ m r (a : Fin 3), Ch5Selection (fun i => D.totalCharge i a) (D.K m r)
  shell_eq : ∀ i, D.C i = 0 ↔ D.shell i
  spectrum_eq : ∀ i, D.spectrum i = D.clockEnergy i
  complementary : Ch6Complementary D.spectrum D.clockComplement D.clockTotal
  normalize_eq : ∀ s, D.physical s → 0 < D.weight s →
    Ch19Prepared D (D.normalize s) ∧ D.repr (D.normalize s) = ch18Normalize (D.repr s)
  calibrated : Ch18CalibrationGoal (Ch19Prepared D) D.actualX
    (fun s r => ch2Trace (ch19Step D (Sum.inr D.xSetting) r (D.repr s))) D.actualP
    (fun s r => ch2Trace (ch19Step D (Sum.inr D.pSetting) r (D.repr s))) D.clock D.compareClock
  clock_advance : ∀ s τ, Ch19Prepared D s →
    D.clock (D.actual (Sum.inl τ) D.referenceResult s) = D.clock s + τ

/-- 物理状態の許容支持を読み出す。 -/
theorem ch19_physical_cone {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (s : S) (hs : D.physical s) :
    Ch19Cone D.C (D.repr s) := (h.operational.2.1 s hs).1

theorem ch19_prepared_density {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (s : S) (hs : Ch19Prepared D s) :
    Ch18Density (D.repr s) := by
  have he := h.operational.2.1 s hs.1
  exact ⟨he.2.1, he.2.2.1, he.2.2.2.symm.trans hs.2⟩

theorem ch19_preparation_surjective {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (A : Ch2Matrix I)
    (hA : Ch19Cone D.C A) (ht : ch2Trace A = 1) :
    ∃ s, Ch19Prepared D s ∧ D.repr s = A := by
  obtain ⟨s, hs, he⟩ := h.operational.2.2.1 A hA
  refine ⟨s, ⟨hs, ?_⟩, he⟩
  rw [(h.operational.2.1 s hs).2.2.2, he, ht]

theorem ch19_physical_shell_support {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (s : S) (hs : D.physical s)
    (i j : I) (hbad : ¬ D.shell i ∨ ¬ D.shell j) : D.repr s i j = 0 := by
  apply (ch19_physical_cone D h s hs).2.2 i j
  rcases hbad with hi | hj
  · exact Or.inl (fun hz => hi ((h.shell_eq i).mp hz))
  · exact Or.inr (fun hz => hj ((h.shell_eq j).mp hz))

theorem ch19_physical_history {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (policy : List R → ℝ ⊕ M)
    (history : List R) (s : S) (hs : Ch19Prepared D s) :
    D.physical (ch18PhysicalRun D.actual policy [] history s) ∧
    D.repr (ch18PhysicalRun D.actual policy [] history s) =
      ch18Run (ch19Step D) policy [] history (D.repr s) ∧
    D.weight (ch18PhysicalRun D.actual policy [] history s) =
      ch18HistoryWeight (ch19Step D) policy history (D.repr s) := by
  have hr := ch18_physical_run D.physical D.repr (Ch19Cone D.C) D.actual D.weight
    (ch19Step D) h.operational policy [] history s hs.1
  exact ⟨hr.1, hr.2, ch18_physical_history_weight D.physical D.repr (Ch19Cone D.C)
    D.actual D.weight (ch19Step D) h.operational policy history s hs.1⟩

theorem ch19_physical_conditional {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (policy : List R → ℝ ⊕ M)
    (history : List R) (s : S) (hs : Ch19Prepared D s)
    (hp : 0 < ch18HistoryWeight (ch19Step D) policy history (D.repr s)) :
    Ch19Prepared D (D.normalize (ch18PhysicalRun D.actual policy [] history s)) ∧
    D.repr (D.normalize (ch18PhysicalRun D.actual policy [] history s)) =
      ch18Normalize (ch18Run (ch19Step D) policy [] history (D.repr s)) := by
  have hr := ch19_physical_history D h policy history s hs
  have hw : 0 < D.weight (ch18PhysicalRun D.actual policy [] history s) := by
    rw [hr.2.2]
    exact hp
  have hn := h.normalize_eq _ hr.1 hw
  refine ⟨hn.1, ?_⟩
  rw [hn.2, hr.2.1]

theorem ch19_physical_tree {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (policy : List R → ℝ ⊕ M)
    (payoff : List R → ℝ) (n : ℕ) (s : S) (hs : Ch19Prepared D s) :
    ch18PhysicalTreeWeight D.actual D.weight policy payoff n [] s =
      ch18TreeWeight (ch19Step D) policy payoff n [] (D.repr s) :=
  ch18_physical_tree D.physical D.repr (Ch19Cone D.C) D.actual D.weight
    (ch19Step D) h.operational policy payoff n [] s hs.1

theorem ch19_physical_tree_total {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (policy : List R → ℝ ⊕ M)
    (n : ℕ) (s : S) (hs : Ch19Prepared D s) :
    ch18PhysicalTreeWeight D.actual D.weight policy (fun _ => 1) n [] s = 1 := by
  rw [ch19_physical_tree D h policy _ n s hs,
    ch18_tree_total _ h.operational.1, (ch19_prepared_density D h s hs).2.2]

theorem ch19_physical_tree_bounds {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (policy : List R → ℝ ⊕ M)
    (payoff : List R → ℝ) (hf : ∀ h, 0 ≤ payoff h ∧ payoff h ≤ 1)
    (n : ℕ) (s : S) (hs : Ch19Prepared D s) :
    0 ≤ ch18PhysicalTreeWeight D.actual D.weight policy payoff n [] s ∧
      ch18PhysicalTreeWeight D.actual D.weight policy payoff n [] s ≤ 1 := by
  rw [ch19_physical_tree D h policy payoff n s hs]
  have hd := ch19_prepared_density D h s hs
  have hb := ch18_tree_bounds (ch19Step D) h.operational.1 policy payoff hf n [] (D.repr s) hd.1
  rw [hd.2.2] at hb
  exact hb

/-- 同じ D のスペクトルと時計補完条件から条件付き自由密度行列を得る。
    これは純粋な時計・系履歴を準備できる場合の比較式。 -/
theorem ch19_clock_density {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (τ : ℝ) (u : TemporalAmplitude I) :
    ch2Outer (ch6Conditional D.b D.clockComplement τ u) =
      ch19Step D (Sum.inl τ) D.referenceResult (ch2Outer u) := by
  rw [ch6_conditional_density D.b D.spectrum D.clockComplement D.clockTotal τ h.complementary u]
  change ch2Outer (ch6SystemAmplitude D.b D.spectrum τ u) =
    ch14Sandwich (ch18CombinedK D.b D.spectrum D.referenceResult D.K (Sum.inl τ)
      D.referenceResult) (ch2Outer u)
  have hK : ch18CombinedK D.b D.spectrum D.referenceResult D.K (Sum.inl τ)
      D.referenceResult = ch18FreeMatrix D.b D.spectrum τ := by
    simp [ch18CombinedK]
  rw [hK]
  exact (ch18_free_outer D.b D.spectrum τ u).symm

/-- 分岐の選択則から同じ D の許容支持と全ベクトルセクター保存を得る。 -/
theorem ch19_model_sector {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (m : ℝ ⊕ M)
    (Q : Vec3) (A : Ch2Matrix I) :
    (∑ r, ch2Trace (ch19SectorRows D.totalCharge Q (ch19Step D m r A))) =
      ch2Trace (ch19SectorRows D.totalCharge Q A) := by
  change (∑ r, ch2Trace (ch19SectorRows D.totalCharge Q
      (ch14Sandwich (ch18CombinedK D.b D.spectrum D.referenceResult D.K m r) A))) =
      ch2Trace (ch19SectorRows D.totalCharge Q A)
  apply ch19_sector_weight_preserved D.totalCharge Q _ A
  · exact ch18_combined_complete D.b D.spectrum D.referenceResult D.K h.complete m
  · intro r
    apply ch19_vector_selection
    intro a
    exact ch19_combined_selection D.b D.spectrum (fun i => D.totalCharge i a)
      D.referenceResult D.K (fun m r => h.chargeSelection m r a) m r

/-- 物理分岐の非選択和でも同一の全共役量セクター重みを得る。 -/
theorem ch19_physical_sector {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (m : ℝ ⊕ M)
    (Q : Vec3) (s : S) (hs : D.physical s) :
    (∑ r, ch2Trace (ch19SectorRows D.totalCharge Q (D.repr (D.actual m r s)))) =
      ch2Trace (ch19SectorRows D.totalCharge Q (D.repr s)) := by
  calc
    _ = ∑ r, ch2Trace (ch19SectorRows D.totalCharge Q (ch19Step D m r (D.repr s))) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [(h.operational.2.2.2.2 m r s hs).2]
    _ = _ := ch19_model_sector D h m Q (D.repr s)

/-- 自由操作の比較式と時計読みを同一の準備状態に適用する。 -/
theorem ch19_physical_free {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) (τ : ℝ) (s : S)
    (hs : Ch19Prepared D s) :
    Ch19Prepared D (D.actual (Sum.inl τ) D.referenceResult s) ∧
    D.repr (D.actual (Sum.inl τ) D.referenceResult s) =
      ch14Sandwich (ch18FreeMatrix D.b D.spectrum τ) (D.repr s) ∧
    D.clock (D.actual (Sum.inl τ) D.referenceResult s) = D.clock s + τ := by
  have ha := h.operational.2.2.2.2 (Sum.inl τ) D.referenceResult s hs.1
  have he : D.repr (D.actual (Sum.inl τ) D.referenceResult s) =
      ch14Sandwich (ch18FreeMatrix D.b D.spectrum τ) (D.repr s) := by
    rw [ha.2]
    simp [ch19Step, ch18SingleStep, ch18CombinedK]
  refine ⟨⟨ha.1, ?_⟩, he, h.clock_advance s τ hs⟩
  rw [(h.operational.2.1 _ ha.1).2.2.2, he, ch18_free_trace,
    (ch19_prepared_density D h s hs).2.2]

/-- 比較スペクトルについての有限 Schrödinger 方程式。空間表示とは未同定。 -/
theorem ch19_clock_schrodinger {S I M R : Type} (D : Ch19Model S I M R)
    (u : TemporalAmplitude I) (i : I) (τ : ℝ) :
    Complex.I * (D.b.hbar : ℂ) *
      deriv (fun t : ℝ => ch6SystemAmplitude D.b D.spectrum t u i) τ =
        ch5DiagonalAction D.spectrum (ch6SystemAmplitude D.b D.spectrum τ u) i :=
  ch6_system_schrodinger D.b D.spectrum u i τ

/-! ## 19.4　条件付き有限再構成の統合定理
一つの D に全条件を課す。異なる模型の存在を合わせて D の存在とはしない。 -/

theorem ch19_reconstruction {S I M R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D) :
    (∀ A : Ch2Matrix I, Ch19Cone D.C A → ch2Trace A = 1 →
      ∃ s, Ch19Prepared D s ∧ D.repr s = A) ∧
    (∀ s, Ch19Prepared D s → Ch18Density (D.repr s)) ∧
    (∀ policy payoff n s, Ch19Prepared D s →
      ch18PhysicalTreeWeight D.actual D.weight policy payoff n [] s =
        ch18TreeWeight (ch19Step D) policy payoff n [] (D.repr s)) ∧
    (∀ policy history s, Ch19Prepared D s →
      0 < ch18HistoryWeight (ch19Step D) policy history (D.repr s) →
      Ch19Prepared D (D.normalize (ch18PhysicalRun D.actual policy [] history s)) ∧
      D.repr (D.normalize (ch18PhysicalRun D.actual policy [] history s)) =
        ch18Normalize (ch18Run (ch19Step D) policy [] history (D.repr s))) ∧
    (∀ s, Ch19Prepared D s →
      D.actualX s = (fun r => ch2Trace (ch19Step D (Sum.inr D.xSetting) r (D.repr s))) ∧
      D.actualP s = (fun r => ch2Trace (ch19Step D (Sum.inr D.pSetting) r (D.repr s))) ∧
      D.clock s = D.compareClock s) ∧
    (∀ m Q s, D.physical s →
      (∑ r, ch2Trace (ch19SectorRows D.totalCharge Q (D.repr (D.actual m r s)))) =
        ch2Trace (ch19SectorRows D.totalCharge Q (D.repr s))) ∧
    (∀ τ s, Ch19Prepared D s →
      Ch19Prepared D (D.actual (Sum.inl τ) D.referenceResult s) ∧
      D.repr (D.actual (Sum.inl τ) D.referenceResult s) =
        ch14Sandwich (ch18FreeMatrix D.b D.spectrum τ) (D.repr s) ∧
      D.clock (D.actual (Sum.inl τ) D.referenceResult s) = D.clock s + τ) := by
  refine ⟨ch19_preparation_surjective D h, ch19_prepared_density D h,
    ch19_physical_tree D h, ch19_physical_conditional D h, ?_,
    ch19_physical_sector D h, ch19_physical_free D h⟩
  intro s hs
  exact h.calibrated.2.2.2 s hs

/-- さらに別の有限比較模型と分岐対応を検証した場合の実験統計。
    右側模型の物理的同定・全状態の許容性はこの式だけからは従わない。 -/
theorem ch19_external_comparison {S I J M R : Type}
    [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
    (D : Ch19Model S I M R) (h : Ch19Conditions D)
    (F : Ch2Matrix I ≃ Ch2Matrix J) (right : Ch18Step J (ℝ ⊕ M) R)
    (hm : Ch18Match F (ch19Step D) right) (policy : List R → ℝ ⊕ M)
    (payoff : List R → ℝ) (n : ℕ) (s : S) (hs : Ch19Prepared D s) :
    ch18PhysicalTreeWeight D.actual D.weight policy payoff n [] s =
      ch18TreeWeight right policy payoff n [] (F (D.repr s)) := by
  rw [ch19_physical_tree D h policy payoff n s hs]
  exact (ch18_tree_match F (ch19Step D) right hm policy payoff n [] (D.repr s)).symm

/-! ## 19.5　同一の有限交換チャネルでの非自明な比較構成
両チャネルの質量殻と全共役量が一致するので、選択則は任意の二次行列に成立。
モード/干渉測定と自由位相の適応実験をこの制約付き空間で同時に実施できる。
交換相互作用も同じチャネル内にあり、非積出力を作る。
実空間の位置・運動量測定や独立に較正された時計の存在例ではない。 -/

theorem ch19_pair_constraint_zero (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (i : Fin 2) :
    ch13PairConstraint b p E F i = 0 :=
  (ch13_pair_constraint_iff b p E F i).mpr (ch5_pair_allowed b p E F hE hF i)

theorem ch19_pair_any_selection (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (K : Ch2Matrix (Fin 2)) :
    Ch5Selection (ch13PairConstraint b p E F) K ∧
      Ch19LabelSelection (ch5TotalCharge E F) K := by
  constructor
  · intro i j h
    exfalso
    apply h
    rw [ch19_pair_constraint_zero b p E F hE hF i,
      ch19_pair_constraint_zero b p E F hE hF j]
  · intro i j h
    exfalso
    apply h
    rw [ch5_total_charge_constant E F i, ch5_total_charge_constant E F j]

theorem ch19_pair_outer_cone (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (u : TemporalAmplitude (Fin 2)) :
    Ch19Cone (ch13PairConstraint b p E F) (ch2Outer u) := by
  apply ch19_outer_cone
  intro i hi
  exact (hi (ch19_pair_constraint_zero b p E F hE hF i)).elim

def ch19PairK (b : ModelParameters) (e : Fin 2 → ℝ) : (ℝ ⊕ Fin 2) → Fin 2 → Ch2Matrix (Fin 2) :=
  ch18CombinedK b e 0 ch18BinaryK

theorem ch19_pair_complete (b : ModelParameters) (e : Fin 2 → ℝ) (m : ℝ ⊕ Fin 2) :
    Ch14Complete (ch19PairK b e m) :=
  ch18_combined_complete b e 0 ch18BinaryK ch18_binary_complete m

theorem ch19_pair_valid (b : ModelParameters) (e : Fin 2 → ℝ) :
    Ch18Valid (ch18SingleStep (ch19PairK b e)) :=
  ch18_single_valid _ (ch19_pair_complete b e)

theorem ch19_pair_run (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (e : Fin 2 → ℝ)
    (policy : List (Fin 2) → ℝ ⊕ Fin 2) (history : List (Fin 2)) :
    Ch19Cone (ch13PairConstraint b p E F)
      (ch18Run (ch18SingleStep (ch19PairK b e)) policy [] history (ch2Outer ch5Output)) := by
  apply ch19_run_cone
  · intro m r
    exact (ch19_pair_any_selection b p E F hE hF (ch19PairK b e m r)).1
  · exact ch19_pair_outer_cone b p E F hE hF ch5Output

theorem ch19_pair_tree_total (b : ModelParameters) (e : Fin 2 → ℝ)
    (policy : List (Fin 2) → ℝ ⊕ Fin 2) (n : ℕ) :
    ch18TreeWeight (ch18SingleStep (ch19PairK b e)) policy (fun _ => 1) n []
      (ch2Outer ch5Output) = 1 := by
  rw [ch18_tree_total _ (ch19_pair_valid b e), ch2_outer_trace, ch5_output_weight]

theorem ch19_pair_sector (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) (e : Fin 2 → ℝ)
    (m : ℝ ⊕ Fin 2) (Q : Vec3) (A : Ch2Matrix (Fin 2)) :
    (∑ r, ch2Trace (ch19SectorRows (ch5TotalCharge E F) Q
      (ch14Sandwich (ch19PairK b e m r) A))) =
        ch2Trace (ch19SectorRows (ch5TotalCharge E F) Q A) :=
  ch19_sector_weight_preserved _ Q _ A (ch19_pair_complete b e m)
    (fun r => (ch19_pair_any_selection b p E F hE hF (ch19PairK b e m r)).2)

/-- 一つの入力と相互作用で交換出力を作り、その出力を同じ制約内の測定で読む。 -/
theorem ch19_exchange_measurement (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b p E F) ∧
    ch14Sandwich ch5ReflectMatrix (ch2Outer ch5Input) = ch2Outer ch5Output ∧
    Ch19Cone (ch13PairConstraint b p E F) (ch2Outer ch5Output) ∧
    ¬ Ch16Product (ch15ExchangeJoint ch5Output) ∧
    ch14MixedProbability ch14ModeK 0 (ch2Outer ch5Output) = 9/25 ∧
    ch14MixedProbability ch14ModeK 1 (ch2Outer ch5Output) = 16/25 := by
  refine ⟨ch13_pair_shell_scattering b p E F, ?_,
    ch19_pair_outer_cone b p E F hE hF _, ch16_exchange_output_entangled, ?_, ?_⟩
  · rw [ch14_sandwich_outer, ch5_reflect_matrix_apply] <;> rfl
  · rw [ch14_mixed_pure_probability, ch14_mode_probability, ch5_output_probability_zero]
  · rw [ch14_mixed_pure_probability, ch14_mode_probability, ch5_output_probability_one]

/-- 質量パラメータ正の模型では E,F の違いを持つ実際の自由許容ラベルを選べる。 -/
theorem ch19_nontrivial_pair_exists (b : ModelParameters) (hm : 0 < b.massParameter) :
    ∃ E F : Vec3, onFreeMassShell b 0 E ∧ onFreeMassShell b 0 F ∧ E 1 ≠ F 1 ∧
      Ch13Scattering ch5ReflectMatrix (ch5TotalCharge E F) (ch13PairConstraint b 0 E F) ∧
      Ch19Cone (ch13PairConstraint b 0 E F) (ch2Outer ch5Output) ∧
      ¬ Ch16Product (ch15ExchangeJoint ch5Output) := by
  obtain ⟨E,F,hE,hF,_,_,hne⟩ := ch5_common_positive_shell_exists b hm
  exact ⟨E,F,hE,hF,hne,ch13_pair_shell_scattering b 0 E F,
    ch19_pair_outer_cone b 0 E F hE hF _,ch16_exchange_output_entangled⟩

/-- 有限交換チャネルで準備できる規格化密度行列が少なくとも二つある。
    物理的準備装置の存在とは区別する。 -/
theorem ch19_pair_two_states (b : ModelParameters) (p E F : Vec3)
    (hE : onFreeMassShell b p E) (hF : onFreeMassShell b p F) :
    ∃ A B : Ch2Matrix (Fin 2), Ch19Cone (ch13PairConstraint b p E F) A ∧
      Ch19Cone (ch13PairConstraint b p E F) B ∧ Ch18Density A ∧ Ch18Density B ∧ A ≠ B := by
  have ha := ch19_pair_outer_cone b p E F hE hF ch5Input
  have hb := ch19_pair_outer_cone b p E F hE hF ch5Output
  refine ⟨ch2Outer ch5Input, ch2Outer ch5Output, ha, hb,
    ⟨ha.1, ha.2.1, (ch2_outer_trace ch5Input).trans ch5_input_weight⟩,
    ⟨hb.1, hb.2.1, (ch2_outer_trace ch5Output).trans ch5_output_weight⟩, ?_⟩
  intro he
  have h1 := congrArg (fun A : Ch2Matrix (Fin 2) => (A 1 1).re) he
  change (ch5Input 1 * star (ch5Input 1)).re =
    (ch5Output 1 * star (ch5Output 1)).re at h1
  rw [ch2_mul_star_self, ch2_mul_star_self, Complex.ofReal_re, Complex.ofReal_re] at h1
  change bornWeight ch5Input 1 = bornWeight ch5Output 1 at h1
  rw [ch5_output_probability_one] at h1
  norm_num [bornWeight, ch5Input] at h1

/-! ## 19.6　別の有限表示との同値性・次元の必要性の区別 -/

theorem ch19_pair_relabel_experiments {J : Type} [Fintype J]
    (f : Fin 2 ≃ J) (b : ModelParameters) (e : Fin 2 → ℝ)
    (policy : List (Fin 2) → ℝ ⊕ Fin 2) (payoff : List (Fin 2) → ℝ) (n : ℕ) :
    ch18TreeWeight (ch18SingleStep (fun m r => ch17Matrix f (ch19PairK b e m r)))
      policy payoff n [] (ch17Matrix f (ch2Outer ch5Output)) =
    ch18TreeWeight (ch18SingleStep (ch19PairK b e)) policy payoff n [] (ch2Outer ch5Output) :=
  ch18_tree_match _ _ _ (ch18_relabel_single_match f (ch19PairK b e))
    policy payoff n [] (ch2Outer ch5Output)

theorem ch19_original_phase_dimension : Module.finrank ℝ PhasePoint = 12 :=
  ch17_original_phase_finrank

/-- 12次元性と二つの制限模型における最小次元は異なる命題である。 -/
theorem ch19_dimension_limits (n : ℕ) (hn : 1 ≤ n) :
    Ch17MinimalDimension Ch17FixedLiftCapacity 4 ∧
    Ch17MinimalDimension (fun d => (n+1)^3 ≤ Module.finrank ℂ (TemporalAmplitude (Ch4Grid d n))) 3 ∧
    (∀ (a b : Fin 3) (v : TemporalAmplitude (Fin ((n+1)^3))),
      ch17FlatShift n a (ch17FlatModulate n b v) = fun j =>
        (if a=b then ch4Root n else 1)*ch17FlatModulate n b (ch17FlatShift n a v) j) :=
  ⟨ch17_fixed_lift_minimal_four, ch17_capacity_minimal_three n hn, ch17_flat_weyl n⟩

theorem ch19_finite_ccr_limit {I : Type} [Fintype I] [Nonempty I]
    (b : ModelParameters) (A B : Ch2Matrix I) :
    ¬ (∀ i, ch3Commutator A B i i = Complex.I * (b.hbar : ℂ)) :=
  ch3_finite_physical_ccr_impossible b A B

theorem ch19_direct_classical_limit {Z I : Type} (f g : Z → ℝ) (u : Ch2BlockAmplitude Z I) :
    ch3DirectRead f (ch3DirectRead g u) = ch3DirectRead g (ch3DirectRead f u) :=
  ch3_classical_commute f g u

/-- 時間の矢の一般化を妨げる可逆な記録消去の既存反例。 -/
theorem ch19_arrow_limit :
    ch15LinearEntropy (ch15Reduced (ch14Blank ch5Output)) = 0 ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Blank ch5Output))) = 288/625 ∧
    ch15LinearEntropy (ch15Reduced (ch14Copy (ch14Copy (ch14Blank ch5Output)))) = 0 :=
  ch15_record_erase_example

/-! ## 19.7　未決仕様の分離と最終監査
以下は一般の物理模型・連続模型の同定に必要となる別々の検査項目。
単なる Prop の定義であり、存在・充足・独立性を証明したわけではない。
同じモデルのデータと適切な連続極限・実験操作から具体化する必要がある。
-/

/-- 同一模型について、有限再構成の上に実空間の量子代数等を同定する追加検査。
    各 Prop は独立に具体化する仕様であり、この定義を満たすことは未証明。 -/
structure Ch19FurtherTests (canonicalBridge spatialObservables continuumDynamics
    stableInteractions thermodynamicArrow physicalBell spinStatistics geometryIdentification : Prop) : Prop where
  canonical : canonicalBridge
  spatial : spatialObservables
  continuum : continuumDynamics
  stable : stableInteractions
  arrow : thermodynamicArrow
  bell : physicalBell
  statistics : spinStatistics
  geometry : geometryIdentification

/-! 結論：有限比較模型の数学的整合性・制限付き観測同値性は検証できる。
`ch19_reconstruction` は同一模型に `Ch19Conditions` が成立する場合の定理であり、
その仮定を十二次元正準構造のみから導出したわけではない。
`ch19_nontrivial_pair_exists` は有限チャネルでの部分的存在証明に限られる。
`Ch19FurtherTests` の各項目は第7〜17章の未決仕様で具体化すべきである。
必要性の判定は再現可能性と独立であり、幾何学的識別のための追加観測が必要。
-/

/-! 先行章の代表的統合定理の依存監査。個別の比較模型を一つの存在定理にしない。 -/
#print axioms ch02_state_certificate
#print axioms ch03_obstruction_certificate
#print axioms ch04_temporal_certificate
#print axioms ch05_dynamics_certificate
#print axioms ch06_clock_certificate
#print axioms ch07_phase_certificate
#print axioms ch08_interference_certificate
#print axioms ch09_observable_certificate
#print axioms ch10_continuum_certificate
#print axioms ch10_limit_weyl_certificate
#print axioms ch11_shell_nr_certificate
#print axioms ch11_relational_certificate
#print axioms ch12_packet_certificate
#print axioms ch13_bound_certificate
#print axioms ch13_scatter_certificate
#print axioms ch14_measurement_certificate
#print axioms ch15_arrow_certificate
#print axioms ch16_bell_certificate
#print axioms ch16_entanglement_certificate
#print axioms ch17_minimality_certificate
#print axioms ch18_operational_certificate

#print axioms ch19_outer_cone
#print axioms ch19_sandwich_supported
#print axioms ch19_sandwich_cone
#print axioms ch19_kraus_cone
#print axioms ch19_sector_sandwich
#print axioms ch19_sector_weight_preserved
#print axioms ch19_combined_selection
#print axioms ch19_run_cone
#print axioms ch19_normalize_cone
#print axioms ch19_preparation_surjective
#print axioms ch19_physical_shell_support
#print axioms ch19_physical_history
#print axioms ch19_physical_conditional
#print axioms ch19_physical_tree
#print axioms ch19_physical_tree_total
#print axioms ch19_physical_tree_bounds
#print axioms ch19_clock_density
#print axioms ch19_model_sector
#print axioms ch19_physical_sector
#print axioms ch19_physical_free
#print axioms ch19_clock_schrodinger
#print axioms ch19_reconstruction
#print axioms ch19_external_comparison
#print axioms ch19_pair_run
#print axioms ch19_pair_tree_total
#print axioms ch19_pair_sector
#print axioms ch19_exchange_measurement
#print axioms ch19_nontrivial_pair_exists
#print axioms ch19_pair_two_states
#print axioms ch19_pair_relabel_experiments
#print axioms ch19_original_phase_dimension
#print axioms ch19_dimension_limits
#print axioms ch19_finite_ccr_limit
#print axioms ch19_direct_classical_limit
#print axioms ch19_arrow_limit

end TemporalReconstruction
