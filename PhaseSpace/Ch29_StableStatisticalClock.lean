module

public import PhaseSpace.Ch28_SpreadingDecoherenceCompetition

/-!
# 第二十九章　保存的な揺らぎと古典時計の統計的安定性

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
実行：lake build +PhaseSpace.Ch29_StableStatisticalClock

目的：Ch26 の自由制約流、Ch27 の保存的交換と条件付き推定、Ch28 の
環境記録、Ch21・21b の方向別履歴を、時計の安定性という観点から整理する。

入力と範囲：
* 有限履歴の標本空間 I と規格化重みを与える。各 Y k は同じ履歴上の
  実数値の時計変位であり、独立性や同時測定可能性を一般には仮定しない。
  これは古典記録の同時分布、又は指定された両立する読出しの模型である。
* 正の平均ドリフト、共分散の上限、環境への共役量移動の上限は条件。
  保存則だけからこれらの条件が成立するとは主張しない。
* 終端の非正変位、途中の非正増分、時計読出しの推定誤差を区別する。
* 自由区間の流パラメータ増分と、区間接続時の時計読みの連続性は入力。
  保存的散乱は共役量の交換を許す。一般の量子測定が座標を保存するとは
  仮定しない。区間間の自由流と散乱を具体的 Hamiltonian から導かない。
* Ch28 の対角保存型位相記録は、同じラベルの時計統計を変えない。
  デコヒーレンスだけで時計の精度が改善するわけではない。
* 時計 POVM、物理時間への較正、三方向の位相対応、実際の熱力学的な
  時間の矢は未決。物理時計の観測同定を行う次章への準備とする。

既存ファイルは変更しない。末尾の公理依存表示は実行時の監査用。
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 29.1　共通履歴上の変位、平均、共分散 -/

/-- 有限集合 S に属する増分を同一の履歴 i について累積する。 -/
def ch29Accum {I K : Type} (S : Finset K) (Y : K → I → ℝ) (i : I) : ℝ :=
  ∑ k ∈ S, Y k i

theorem ch29_mean_sum {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) :
    ch26Mean w (fun i => ∑ k ∈ S, Y k i) = ∑ k ∈ S, ch26Mean w (Y k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ch26_mean_const]
  | @insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    rw [ch26_mean_add, ih]

theorem ch29_accum_mean {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) :
    ch26Mean w (ch29Accum S Y) = ∑ k ∈ S, ch26Mean w (Y k) :=
  ch29_mean_sum w S Y

theorem ch29_center_sum {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) (i : I) :
    ch26Center w (ch29Accum S Y) i = ∑ k ∈ S, ch26Center w (Y k) i := by
  unfold ch26Center ch29Accum
  rw [ch29_mean_sum, Finset.sum_sub_distrib]

/-- 分散の二重和。対角は個別分散、非対角は共分散を二度ずつ数える。
    独立性は一切不要。 -/
theorem ch29_correlated_variance {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) :
    ch26Var w (ch29Accum S Y) = ∑ k ∈ S, ∑ l ∈ S, ch26Cov w (Y k) (Y l) := by
  unfold ch26Var
  have h : (fun i => (ch26Center w (ch29Accum S Y) i)^2) =
      (fun i => ∑ k ∈ S, ∑ l ∈ S, ch26Center w (Y k) i * ch26Center w (Y l) i) := by
    funext i
    rw [ch29_center_sum, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [h, ch29_mean_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ch29_mean_sum] <;> rfl

/-- 任意の共分散上限行列を使った累積分散の上限。負の共分散も許す。 -/
theorem ch29_covariance_budget {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) (B : K → K → ℝ)
    (h : ∀ k ∈ S, ∀ l ∈ S, ch26Cov w (Y k) (Y l) ≤ B k l) :
    ch26Var w (ch29Accum S Y) ≤ ∑ k ∈ S, ∑ l ∈ S, B k l := by
  rw [ch29_correlated_variance]
  exact Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun l hl => h k hk l hl))

/-- 無相関ならば個別分散の和。独立性より弱い二次モーメント条件。 -/
theorem ch29_uncorrelated_variance {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ)
    (h : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ch26Cov w (Y k) (Y l) = 0) :
    ch26Var w (ch29Accum S Y) = ∑ k ∈ S, ch26Var w (Y k) := by
  classical
  rw [ch29_correlated_variance]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    (∑ l ∈ S, ch26Cov w (Y k) (Y l)) =
        ∑ l ∈ S, if l = k then ch26Var w (Y k) else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      by_cases he : l = k
      · subst l
        simp [ch26_cov_self]
      · rw [if_neg he, h k hk l hl (Ne.symm he)]
    _ = _ := by simp [hk]

/-- 共通分散 V と共通非対角共分散 C の比較模型。相関係数 C/V の
    存在を要求しないため V=0 でも記述できる。 -/
theorem ch29_equal_covariance_variance {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) (V C : ℝ)
    (hd : ∀ k ∈ S, ch26Var w (Y k) = V)
    (ho : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ch26Cov w (Y k) (Y l) = C) :
    ch26Var w (ch29Accum S Y) = (S.card : ℝ)*V +
      (S.card : ℝ)*((S.card : ℝ)-1)*C := by
  classical
  rw [ch29_correlated_variance]
  have hrow : ∀ k ∈ S, (∑ l ∈ S, ch26Cov w (Y k) (Y l)) =
      (S.card : ℝ)*C+(V-C) := by
    intro k hk
    calc
      _ = ∑ l ∈ S, (C + if l = k then V-C else 0) := by
        apply Finset.sum_congr rfl
        intro l hl
        by_cases he : l = k
        · subst l
          rw [ch26_cov_self, hd k hk, if_pos rfl]
          ring
        · rw [if_neg he, ho k hk l hl (Ne.symm he), add_zero]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [hk, nsmul_eq_mul]
  calc
    _ = ∑ k ∈ S, ((S.card : ℝ)*C+(V-C)) := Finset.sum_congr rfl hrow
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- 共通平均と共通共分散 C の下での相対分散。
    C=0 なら V/(N m²)、C=V なら V/m²。中間の相関も同じ式で扱う。 -/
theorem ch29_equal_covariance_relative {I K : Type} [Fintype I]
    (w : Ch26Distribution I) (S : Finset K) (Y : K → I → ℝ)
    (m V C : ℝ) (hN : 0 < S.card) (hm : m ≠ 0)
    (hmean : ∀ k ∈ S, ch26Mean w (Y k) = m)
    (hd : ∀ k ∈ S, ch26Var w (Y k) = V)
    (ho : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ch26Cov w (Y k) (Y l) = C) :
    ch26Var w (ch29Accum S Y)/(ch26Mean w (ch29Accum S Y))^2 =
      (V+((S.card : ℝ)-1)*C)/((S.card : ℝ)*m^2) := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hmean' : ch26Mean w (ch29Accum S Y) = (S.card : ℝ)*m := by
    rw [ch29_accum_mean]
    calc
      _ = ∑ _k ∈ S, m := Finset.sum_congr rfl hmean
      _ = _ := by simp [nsmul_eq_mul]
  rw [ch29_equal_covariance_variance w S Y V C hd ho, hmean']
  field_simp [hn, hm] <;> ring

/-! ## 29.2　統計的時計の進行と終端の逆行確率 -/

theorem ch29_clock_positive_drift {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) (m : ℝ)
    (h : ∀ k ∈ S, m ≤ ch26Mean w (Y k)) :
    (S.card : ℝ)*m ≤ ch26Mean w (ch29Accum S Y) := by
  rw [ch29_accum_mean]
  calc
    _ = ∑ _k ∈ S, m := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

/-- Cantelli 型上限を一般の相関を持つ累積変位に適用する。 -/
theorem ch29_cantelli_reverse_bound {I K : Type} [Fintype I] (w : Ch26Distribution I)
    (S : Finset K) (Y : K → I → ℝ) (hm : 0 < ch26Mean w (ch29Accum S Y)) :
    ch26NonpositiveWeight w (ch29Accum S Y) ≤
      ch26Var w (ch29Accum S Y) /
        ((ch26Mean w (ch29Accum S Y))^2+ch26Var w (ch29Accum S Y)) :=
  ch26_cantelli_reverse_bound w (ch29Accum S Y) hm

/-- 平均の下限 M>0 と分散上限 B だけで逆行確率を評価する。
    B は共分散の和から導くことができる。 -/
theorem ch29_reverse_budget {I : Type} [Fintype I] (w : Ch26Distribution I)
    (f : I → ℝ) (M B : ℝ) (hM : 0 < M)
    (hm : M ≤ ch26Mean w f) (hv : ch26Var w f ≤ B) :
    ch26NonpositiveWeight w f ≤ B/(M^2+B) := by
  let μ := ch26Mean w f
  let V := ch26Var w f
  have hμ : 0 < μ := lt_of_lt_of_le hM hm
  have hV : 0 ≤ V := ch26_var_nonneg w f
  have hB : 0 ≤ B := le_trans hV hv
  have hd₁ : 0 < μ^2+V := add_pos_of_pos_of_nonneg (pow_pos hμ 2) hV
  have hd₂ : 0 < M^2+B := add_pos_of_pos_of_nonneg (pow_pos hM 2) hB
  have hsq : M^2 ≤ μ^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ μ+M)
    nlinarith only [hh]
  have hc : V*(M^2) ≤ B*(μ^2) :=
    le_trans (mul_le_mul_of_nonneg_left hsq hV)
      (mul_le_mul_of_nonneg_right hv (sq_nonneg μ))
  calc
    _ ≤ V/(μ^2+V) := ch26_cantelli_reverse_bound w f hμ
    _ ≤ _ := by
      apply (div_le_div_iff₀ hd₁ hd₂).2
      nlinarith only [hc]

/-- 各変位の平均が m、分散が V、異なる変位の共分散が零ならば
    累積の停止・逆行確率は V/(N m²+V) 以下。独立反復を含む。 -/
theorem ch29_independent_concentration {I K : Type} [Fintype I]
    (w : Ch26Distribution I) (S : Finset K) (Y : K → I → ℝ)
    (m V : ℝ) (hN : 0 < S.card) (hm : 0 < m)
    (hmean : ∀ k ∈ S, ch26Mean w (Y k) = m)
    (hvar : ∀ k ∈ S, ch26Var w (Y k) = V)
    (hcov : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ch26Cov w (Y k) (Y l) = 0) :
    ch26NonpositiveWeight w (ch29Accum S Y) ≤ V/((S.card : ℝ)*m^2+V) := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hN
  have hmean' : ch26Mean w (ch29Accum S Y) = (S.card : ℝ)*m := by
    rw [ch29_accum_mean]
    calc
      _ = ∑ _k ∈ S, m := Finset.sum_congr rfl hmean
      _ = _ := by simp [nsmul_eq_mul]
  have hvar' : ch26Var w (ch29Accum S Y) = (S.card : ℝ)*V := by
    rw [ch29_uncorrelated_variance w S Y hcov]
    calc
      _ = ∑ _k ∈ S, V := Finset.sum_congr rfl hvar
      _ = _ := by simp [nsmul_eq_mul]
  have hd : 0 < ch26Mean w (ch29Accum S Y) := by rw [hmean']; exact mul_pos hn hm
  have hh := ch29_cantelli_reverse_bound w S Y hd
  rw [hmean', hvar'] at hh
  have he : ((S.card : ℝ)*m)^2+(S.card : ℝ)*V =
      (S.card : ℝ)*((S.card : ℝ)*m^2+V) := by ring
  rw [he] at hh
  have hV : 0 ≤ V := by
    have hv := ch26_var_nonneg w (ch29Accum S Y)
    rw [hvar'] at hv
    by_contra hnV
    have hh' := mul_neg_of_pos_of_neg hn (lt_of_not_ge hnV)
    exact (not_lt_of_ge hv) hh'
  have hd' : 0 < (S.card : ℝ)*m^2+V :=
    add_pos_of_pos_of_nonneg (mul_pos hn (pow_pos hm 2)) hV
  have hc : (S.card : ℝ)*V / ((S.card : ℝ)*((S.card : ℝ)*m^2+V)) =
      V/((S.card : ℝ)*m^2+V) := by
    field_simp [ne_of_gt hn, ne_of_gt hd'] <;> ring
  rwa [hc] at hh

/-- Ch21 の独立再準備 instrument に対する既存の Chebyshev 上限。
    一般履歴の無相関条件がこの instrument から自動的に得られるとの
    新たな同定は主張しない。Ch21 自身の終端評価をそのまま使う。 -/
theorem ch29_ch21_independent_reverse (q a b : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (N : ℕ) (hN : 0 < N) (hm : 0 < ch21Mean q a b) :
    ch21Reverse q a b N ≤ ch21Variance q a b/((N : ℝ)*(ch21Mean q a b)^2) :=
  ch21_reverse_bound q a b hq h1 N hN hm

/-- 同じ共役量の揺らぎが保持される場合は N² の分散。
    反復によって相対分散は減少しない。 -/
theorem ch29_preserved_fluctuation {I : Type} [Fintype I] (w : Ch26Distribution I)
    (v : I → ℝ) (N : ℕ) (hN : 0 < N) (hm : ch26Mean w v ≠ 0) :
    ch26Var w (fun i => (N : ℝ)*v i) = (N : ℝ)^2*ch26Var w v ∧
    ch26Var w (fun i => (N : ℝ)*v i) / (ch26Mean w (fun i => (N : ℝ)*v i))^2 =
      ch26Var w v/(ch26Mean w v)^2 :=
  ⟨ch26_persistent_variance w v N, ch26_persistent_relative_variance w v N hN hm⟩

/-- 同一速度を保持する場合、終端逆行の事象そのものが回数によらない。 -/
theorem ch29_persistent_reverse_exact {I : Type} [Fintype I] (w : Ch26Distribution I)
    (v : I → ℝ) (N : ℕ) (hN : 0 < N) :
    ch26NonpositiveWeight w (fun i => (N : ℝ)*v i) = ch26NonpositiveWeight w v := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold ch26NonpositiveWeight
  apply ch26_mean_congr
  intro i
  have h : (N : ℝ)*v i ≤ 0 ↔ v i ≤ 0 := by
    constructor
    · intro h
      by_contra hp
      exact (not_lt_of_ge h) (mul_pos hn (lt_of_not_ge hp))
    · intro hv
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn) hv
  by_cases hv : v i ≤ 0
  · simp [hv, h.mpr hv]
  · have hn' : ¬ (N : ℝ)*v i ≤ 0 := fun ht => hv (h.mp ht)
    simp [hv, hn']

/-! ## 29.3　途中の逆行と終端の逆行を区別する -/

/-- 選択した増分のうち一つでも非正となる事象。 -/
def ch29AnyNonpositive {I K : Type} [Fintype I]
    (w : Ch26Distribution I) (S : Finset K) (Y : K → I → ℝ) : ℝ := by
  classical
  exact ch26Mean w (fun i => if ∃ k ∈ S, Y k i ≤ 0 then 1 else 0)

/-- 和事象の上限。独立性は不要。 -/
theorem ch29_any_reverse_union_bound {I K : Type} [Fintype I]
    (w : Ch26Distribution I) (S : Finset K) (Y : K → I → ℝ) :
    ch29AnyNonpositive w S Y ≤ ∑ k ∈ S, ch26NonpositiveWeight w (Y k) := by
  classical
  unfold ch29AnyNonpositive ch26NonpositiveWeight
  rw [← ch29_mean_sum]
  apply ch26_mean_mono
  intro i
  have hn : ∀ l ∈ S, 0 ≤ (if Y l i ≤ 0 then (1 : ℝ) else 0) := by
    intro l hl
    split_ifs <;> norm_num
  by_cases h : ∃ k ∈ S, Y k i ≤ 0
  · rw [if_pos h]
    obtain ⟨k, hk, hy⟩ := h
    have hh : (if Y k i ≤ 0 then (1 : ℝ) else 0) ≤
        ∑ l ∈ S, (if Y l i ≤ 0 then (1 : ℝ) else 0) := by
      exact Finset.single_le_sum
        (f := fun l : K => if Y l i ≤ 0 then (1 : ℝ) else 0)
        hn hk
    simpa [hy] using hh
  · rw [if_neg h]
    exact Finset.sum_nonneg hn

theorem ch29_any_reverse_cantelli {I K : Type} [Fintype I]
    (w : Ch26Distribution I) (S : Finset K) (Y : K → I → ℝ)
    (hm : ∀ k ∈ S, 0 < ch26Mean w (Y k)) :
    ch29AnyNonpositive w S Y ≤ ∑ k ∈ S,
      ch26Var w (Y k)/((ch26Mean w (Y k))^2+ch26Var w (Y k)) := by
  exact le_trans (ch29_any_reverse_union_bound w S Y)
    (Finset.sum_le_sum (fun k hk => ch26_cantelli_reverse_bound w (Y k) (hm k hk)))

/-- すべての支持された履歴で各増分が正なら途中停止・逆行の確率は零。 -/
theorem ch29_positive_support {I K : Type} [Fintype I]
    (w : Ch26Distribution I) (S : Finset K) (Y : K → I → ℝ)
    (h : ∀ i, w.weight i ≠ 0 → ∀ k ∈ S, 0 < Y k i) :
    ch29AnyNonpositive w S Y = 0 := by
  classical
  unfold ch29AnyNonpositive ch26Mean
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : w.weight i = 0
  · simp [hi]
  · have hn : ¬ ∃ k ∈ S, Y k i ≤ 0 := by
      rintro ⟨k, hk, hle⟩
      exact (not_lt_of_ge hle) (h i hi k hk)
    simp [hn]

/-! ## 29.4　区間自由流と保存的散乱 -/

/-- 自由区間 k の投影共役量。方向 n は固定した時計候補。 -/
def ch29Rate {I : Type} (n : Vec3) (z : ℕ → I → PhasePoint) (k : ℕ) (i : I) : ℝ :=
  ch26ClockRate n (z k i)

/-- h k は古典時刻ではなく、自由流の正に選んだパラメータ増分。 -/
def ch29Increment {I : Type} (n : Vec3) (z : ℕ → I → PhasePoint)
    (h : ℕ → ℝ) (k : ℕ) (i : I) : ℝ := h k * ch29Rate n z k i

/-- 自由区間の末端と次の始点で時計の読みが一致する場合に、実際の
    端点差と累積変位が一致する。散乱で読みが連続であることは入力。 -/
theorem ch29_piecewise_clock {I : Type} (b : ModelParameters) (n : Vec3)
    (z : ℕ → I → PhasePoint) (h : ℕ → ℝ)
    (hjoin : ∀ k i, ch26ClockRead n (z (k+1) i) =
      ch26ClockRead n (ch20ConstraintFlow b (h k) (z k i))) (N : ℕ) (i : I) :
    ch26ClockRead n (z N i) - ch26ClockRead n (z 0 i) =
      ch29Accum (Finset.range N) (ch29Increment n z h) i := by
  induction N with
  | zero => simp [ch29Accum]
  | succ k ih =>
    have hj := hjoin k i
    rw [ch26_clock_read_flow] at hj
    change ch26ClockRead n (z (k+1) i)-ch26ClockRead n (z 0 i) =
      ∑ l ∈ Finset.range (k+1), ch29Increment n z h l i
    rw [Finset.sum_range_succ]
    change ch26ClockRead n (z k i)-ch26ClockRead n (z 0 i) =
      ∑ l ∈ Finset.range k, ch29Increment n z h l i at ih
    simp only [ch29Increment, ch29Rate] at ih ⊢
    linarith only [hj, ih]

/-- 区間接続を仮定した実際の端点差に対する Cantelli 上限。
    共通履歴上の累積変位と時計候補の読出しを結びつける。 -/
theorem ch29_piecewise_reverse_bound {I : Type} [Fintype I] (w : Ch26Distribution I)
    (b : ModelParameters) (n : Vec3) (z : ℕ → I → PhasePoint) (h : ℕ → ℝ)
    (hjoin : ∀ k i, ch26ClockRead n (z (k+1) i) =
      ch26ClockRead n (ch20ConstraintFlow b (h k) (z k i))) (N : ℕ) (M B : ℝ)
    (hM : 0 < M)
    (hm : M ≤ ch26Mean w (ch29Accum (Finset.range N) (ch29Increment n z h)))
    (hv : ch26Var w (ch29Accum (Finset.range N) (ch29Increment n z h)) ≤ B) :
    ch26NonpositiveWeight w (fun i => ch26ClockRead n (z N i)-ch26ClockRead n (z 0 i)) ≤
      B/(M^2+B) := by
  have he : (fun i => ch26ClockRead n (z N i)-ch26ClockRead n (z 0 i)) =
      ch29Accum (Finset.range N) (ch29Increment n z h) := by
    funext i
    exact ch29_piecewise_clock b n z h hjoin N i
  rw [he]
  exact ch29_reverse_budget w _ M B hM hm hv

/-- 保存則をステップごとに課した場合の固定全量。env は環境の投影共役量。
    一成分に限定した結果であり、物理模型では全ベクトルの保存も要検査。 -/
theorem ch29_total_charge_persistent {I : Type} (n : Vec3)
    (z : ℕ → I → PhasePoint) (env : ℕ → I → ℝ)
    (h : ∀ k i, ch29Rate n z k i + env k i = ch29Rate n z (k+1) i + env (k+1) i)
    (k : ℕ) (i : I) :
    ch29Rate n z 0 i+env 0 i = ch29Rate n z k i+env k i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (h k i)

/-- 各散乱で全量を保存するなら対象の累積共役量移動は環境の逆向きの移動。 -/
theorem ch29_cumulative_transfer {I : Type} (n : Vec3) (z : ℕ → I → PhasePoint)
    (env : ℕ → I → ℝ)
    (h : ∀ k i, ch29Rate n z k i + env k i = ch29Rate n z (k+1) i + env (k+1) i)
    (k : ℕ) (i : I) :
    ch29Rate n z k i-ch29Rate n z 0 i = -(env k i-env 0 i) :=
  ch27_charge_transfer_balance _ _ _ _ (ch29_total_charge_persistent n z env h k i)

/-- 初期進行率が a 以上、環境への累積交換が B 以下なら、a-B 以上を保持。
    B は一回の交換量ではなく初期値からの総変化の上限。 -/
theorem ch29_rate_lower {I : Type} (n : Vec3) (z : ℕ → I → PhasePoint)
    (env : ℕ → I → ℝ)
    (h : ∀ k i, ch29Rate n z k i+env k i = ch29Rate n z (k+1) i+env (k+1) i)
    (k : ℕ) (i : I) (a B : ℝ) (ha : a ≤ ch29Rate n z 0 i)
    (hB : |env k i-env 0 i| ≤ B) : a-B ≤ ch29Rate n z k i := by
  have ht := ch29_cumulative_transfer n z env h k i
  have hb := (abs_le.mp hB).2
  linarith

/-- 条件付き相互作用安定性。保存則だけで B<a が従うわけではない。
    有限履歴の支持上で正の増分を保証する。 -/
theorem ch29_interaction_stability {I : Type} [Fintype I] (w : Ch26Distribution I)
    (n : Vec3) (z : ℕ → I → PhasePoint) (env : ℕ → I → ℝ) (h : ℕ → ℝ)
    (N : ℕ) (a B : ℝ) (hmargin : B < a)
    (hcon : ∀ k i, ch29Rate n z k i+env k i = ch29Rate n z (k+1) i+env (k+1) i)
    (hinit : ∀ i, w.weight i ≠ 0 → a ≤ ch29Rate n z 0 i)
    (hmove : ∀ k ∈ Finset.range N, ∀ i, w.weight i ≠ 0 → |env k i-env 0 i| ≤ B)
    (hstep : ∀ k ∈ Finset.range N, 0 < h k) :
    ch29AnyNonpositive w (Finset.range N) (ch29Increment n z h) = 0 := by
  apply ch29_positive_support
  intro i hi k hk
  have hr := ch29_rate_lower n z env hcon k i a B (hinit i hi) (hmove k hk i hi)
  have hp : 0 < ch29Rate n z k i := lt_of_lt_of_le (sub_pos.mpr hmargin) hr
  exact mul_pos (hstep k hk) hp

/-- 時計読出しが区間の接続で連続なら、増分の符号と実際の端点差の符号が一致。
    これを上の相互作用安定性の定理と組み合わせられる。 -/
theorem ch29_step_reading {I : Type} (b : ModelParameters) (n : Vec3)
    (z : ℕ → I → PhasePoint) (h : ℕ → ℝ)
    (hjoin : ∀ k i, ch26ClockRead n (z (k+1) i) =
      ch26ClockRead n (ch20ConstraintFlow b (h k) (z k i))) (k : ℕ) (i : I) :
    ch26ClockRead n (z (k+1) i)-ch26ClockRead n (z k i) = ch29Increment n z h k i := by
  rw [hjoin k i, ch26_clock_read_flow]
  unfold ch29Increment ch29Rate
  ring

/-- 保存だけでは正の進行を保証しない明示的反例（射影成分の交換）。
    これは具体的な質量殻上の散乱行列の構成ではない。 -/
theorem ch29_conservation_not_enough :
    ∃ a₀ b₀ a₁ b₁ : ℝ, a₀+b₀ = a₁+b₁ ∧ 0 < a₀ ∧ a₁ < 0 := by
  refine ⟨1, -1, -1, 1, ?_, ?_, ?_⟩ <;> norm_num

/-! ## 29.5　環境の読出しによる時計進行率の推定 -/

/-- 記録 r に対する推定値 g r が正の閾値 a を超える（又は等しい）にも
    かかわらず、真のラベル f i が非正である事象の重み。これは誤受理の
    同時確率であり、受理したことを条件とする確率ではない。 -/
def ch29FalseForward {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (g : R → ℝ) (a : ℝ) : ℝ :=
  ∑ r, ∑ i, J.weight i r * (if a ≤ g r ∧ f i ≤ 0 then 1 else 0)

/-- 正の閾値 a を用いた誤受理率の二乗誤差による上限。 -/
theorem ch29_false_forward_risk {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (g : R → ℝ) (a : ℝ) (ha : 0 < a) :
    ch29FalseForward J f g a * a^2 ≤ ∑ r, ch27ColumnRisk J f r (g r) := by
  unfold ch29FalseForward ch27ColumnRisk
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : a ≤ g r ∧ f i ≤ 0
  · rw [if_pos h, mul_one]
    have hd : a ≤ g r-f i := by linarith [h.1, h.2]
    have hh := mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ g r-f i+a)
    apply mul_le_mul_of_nonneg_left _ (J.nonneg i r)
    nlinarith only [hh]
  · rw [if_neg h, mul_zero, zero_mul]
    exact mul_nonneg (J.nonneg i r) (sq_nonneg _)

/-- 条件付き平均による判定なら、平均事後分散が直接誤受理率を制約する。 -/
theorem ch29_posterior_false_forward {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (a : ℝ) (ha : 0 < a) :
    ch29FalseForward J f (ch27ConditionalMean J f) a ≤
      ch27ExpectedPosteriorVar J f/a^2 := by
  apply (le_div_iff₀ (pow_pos ha 2)).2
  exact ch29_false_forward_risk J f (ch27ConditionalMean J f) a ha

/-- 固定全量と較正誤差 ε を使えば、条件付き平均を使う時計の誤受理の
    同時確率は ε²/a² 以下。Ch27 の事後分散評価を直接継承する。 -/
theorem ch29_calibrated_record_stability {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) (bhat : R → ℝ) (Q ε a : ℝ)
    (hε : 0 ≤ ε) (ha : 0 < a)
    (h : ∀ i r, J.weight i r ≠ 0 → |f i+bhat r-Q| ≤ ε) :
    ch29FalseForward J f (ch27ConditionalMean J f) a ≤ ε^2/a^2 := by
  exact le_trans (ch29_posterior_false_forward J f a ha)
    (div_le_div_of_nonneg_right
      (ch27_calibrated_expected_variance_bound J f bhat Q ε hε h) (sq_nonneg a))

/-- 全期待値：環境を読んで推定することは、結果を平均したドリフトを
    自動的に変えるわけではない。 -/
theorem ch29_record_mean_preserved {I R : Type} [Fintype I] [Fintype R]
    (J : Ch27Joint I R) (f : I → ℝ) :
    ch26Mean (ch27RecordDistribution J) (ch27ConditionalMean J f) =
      ch26Mean (ch27TargetDistribution J) f := ch27_total_mean J f

/-! ## 29.6　環境記録と非選択的な時計統計 -/

/-- 密度行列の対角を使った指定ラベルの読出し評価。
    A が密度行列で、ラベルが物理的に較正された場合に確率的意味を持つ。 -/
def ch29DiagonalEval {I : Type} [Fintype I] (A : Ch2Matrix I) (f : I → ℝ) : ℝ :=
  ∑ i, (A i i).re * f i

/-- Ch28 の対角保存型位相記録では、任意のラベル読出しの評価が不変。
    位置・時計の非可換な一般測定について不変とは主張しない。 -/
theorem ch29_dephase_clock_statistics {I R : Type} [Fintype I] [Fintype R]
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (N : ℕ) (f : I → ℝ) :
    ch29DiagonalEval (ch28History ν a A N) f = ch29DiagonalEval A f := by
  unfold ch29DiagonalEval
  apply Finset.sum_congr rfl
  intro i _
  rw [ch28_history_diagonal]

/-- 時計の非正増分の確率は位相記録後も同じ。環境記録によりコヒーレンスは
    減少し得るが、同じ対角ラベルの時計がより安定するとは限らない。 -/
theorem ch29_dephase_reverse_unchanged {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ)
    (A : Ch2Matrix I) (hdiag : ∀ i, (A i i).re = w.weight i)
    (N : ℕ) (v : I → ℝ) :
    ch29DiagonalEval (ch28History ν a A N) (fun i => if v i ≤ 0 then 1 else 0) =
      ch26NonpositiveWeight w v := by
  rw [ch29_dephase_clock_statistics]
  unfold ch29DiagonalEval ch26NonpositiveWeight ch26Mean
  apply Finset.sum_congr rfl
  intro i _
  rw [hdiag i]

/-- 共通の有限ラベル上で、時計の正ドリフトに対する上限と環境記録の
    コヒーレンス減衰を同時に評価する。反跳なしの位相記録比較模型。 -/
theorem ch29_clock_record_certificate {I R : Type} [Fintype I] [Fintype R]
    (w : Ch26Distribution I) (v : I → ℝ) (M B : ℝ)
    (hM : 0 < M) (hm : M ≤ ch26Mean w v) (hvar : ch26Var w v ≤ B)
    (ν : ℕ → Ch26Distribution R) (a : ℕ → I → R → ℝ) (A : Ch2Matrix I)
    (hdiag : ∀ i, (A i i).re = w.weight i) (N : ℕ) (i j : I)
    (η : ℝ) (hη : 0 ≤ η) (hγ : ∀ k, ‖ch28Gamma (ν k) (a k) i j‖ ≤ η) :
    ch29DiagonalEval (ch28History ν a A N) (fun l => if v l ≤ 0 then 1 else 0) ≤ B/(M^2+B) ∧
    ‖ch28History ν a A N i j‖ ≤ ‖A i j‖*η^N := by
  constructor
  · rw [ch29_dephase_reverse_unchanged w ν a A hdiag N v]
    exact ch29_reverse_budget w v M B hM hm hvar
  · exact ch28_repeated_scattering_bound ν a A N i j η hη hγ

/-! ## 29.7　監査対象と次章への限定

* Ch21b の群ごとの方向は群内の統計であり、群を混合した正ドリフトは
  一般に存在しない。本章の正平均上限は選択した群に適用する場合に限る。
* 反復回数と制約流パラメータは物理時計の秒数とは異なる。
* 正の平均は経路ごとの単調性を意味しない。終端確率と和事象を区別した。
* 保存則・有限分布・座標接続・相関上限・較正を組み合わせるための
  定理であり、これらが自然の散乱から成立することは未証明。
* 共変 POVM による時計と三次元位相対応の同時実装は Ch30 の課題。
-/

#print axioms ch29_correlated_variance
#print axioms ch29_equal_covariance_variance
#print axioms ch29_equal_covariance_relative
#print axioms ch29_independent_concentration
#print axioms ch29_reverse_budget
#print axioms ch29_persistent_reverse_exact
#print axioms ch29_any_reverse_cantelli
#print axioms ch29_piecewise_clock
#print axioms ch29_piecewise_reverse_bound
#print axioms ch29_interaction_stability
#print axioms ch29_calibrated_record_stability
#print axioms ch29_dephase_reverse_unchanged
#print axioms ch29_clock_record_certificate
#print axioms ch29_any_reverse_union_bound

end TemporalReconstruction
