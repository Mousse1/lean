module

public import PhaseSpace.Ch02_Hybrid

/-!
# 第一部　基礎仮定と数学的限界
# 第三章　量子性の導出に関する不可能性定理
## 十二次元拡張相空間における量子力学の幾何学的再構成

Lean 4.37.0-rc1 / 対応する mathlib を想定。実コンパイル未確認。
第一・第二章の定義を継承する。実行：lake build +PhaseSpace.Ch03_Obstruction

### 継承・比較条件
F1–F4, B1–B4 は前章と同じ。各定理は明示した制限の下での否定的結果である。
古典ラベルの直接読出し・古典的確率の後処理、単一の固定時計方向、
有限次元、線形正準構造保存写像などを、理論全体の普遍的な仮定とはしない。
有限Weyl容量の定理は共通の非零同時固有ベクトルを出発点にする条件付き定理。
可換な有限次元ユニタリ族から同時固有ベクトルを得る一般のスペクトル論は
別途接続する。三方向のWeyl関係そのものを本章の物理的入力にはしない。

### 証明範囲
1. 内部位相変換で直接の空間周辺確率・古典的後処理は変わらない。
2. 対角状態だけの凸混合では非対角成分が生成されない。
3. 古典ラベルの直接読出しは可換。共通分布の確率的後処理は共同分布を持つ。
4. 有限非零次元では厳密な連続CCRは不可能（交換子のトレース）。
5. 線形正準形式保存写像による6次元から4次元への埋込みは不可能。
6. 有限Weyl対三組の同時固有値軌道に基づく容量下限 N^3。
7. 周期時計の大域単調性、固定時計方向に沿う位相、位相一致の非一意性。
8. 保存量・規格化だけでは状態変換を一意に決定しない。

これらはH3–H5の一般的な否定ではない。観測装置との結合・制約縮約・
非線形量子的符号化・連続極限等を比較するための必要条件・反例である。
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 3.1　位相のみの操作と古典的な位置読出し -/

/-- 位置等の古典的事象を含む確率の後処理。f は固定された応答関数。 -/
def ch3ClassicalRead {Z I : Type} [Fintype Z] [Fintype I]
    (f : Z → ℝ) (ρ : Ch2HybridState Z I) : ℝ :=
  ∑ z, f z * ch2SpatialProbability ρ z

theorem ch3_read_bounds {Z I : Type} [Fintype Z] [Fintype I]
    (f : Z → ℝ) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1)
    (ρ : Ch2HybridState Z I) : 0 ≤ ch3ClassicalRead f ρ ∧ ch3ClassicalRead f ρ ≤ 1 := by
  constructor
  · unfold ch3ClassicalRead
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (h0 z) (ch2_spatial_nonneg ρ z))
  · unfold ch3ClassicalRead
    calc
      _ ≤ ∑ z, ch2SpatialProbability ρ z := by
        apply Finset.sum_le_sum
        intro z _
        have h := mul_le_mul_of_nonneg_right (h1 z) (ch2_spatial_nonneg ρ z)
        simpa only [one_mul] using h
      _ = 1 := ch2_spatial_normalized ρ

theorem ch3_read_same_marginal {Z I : Type} [Fintype Z] [Fintype I]
    (f : Z → ℝ) (ρ σ : Ch2HybridState Z I)
    (h : ∀ z, ch2SpatialProbability ρ z = ch2SpatialProbability σ z) :
    ch3ClassicalRead f ρ = ch3ClassicalRead f σ := by
  unfold ch3ClassicalRead
  apply Finset.sum_congr rfl
  intro z _
  rw [h z]

theorem ch3_phase_blind_read {Z I : Type} [Fintype Z] [Fintype I]
    (f : Z → ℝ) (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1)
    (ρ : Ch2HybridState Z I) :
    ch3ClassicalRead f (ch2RephaseState s hs ρ) = ch3ClassicalRead f ρ :=
  ch3_read_same_marginal f _ _ (ch2_rephaseState_spatial s hs ρ)

/-- 位置の部分集合の確率。z は相空間ラベルなので同じ位置を持つ複数 z も許す。 -/
def ch3PositionEvent {Z I : Type} [Fintype Z] [Fintype I]
    (L : Ch2Labels Z I) (B : Set SpaceCoordinates) (ρ : Ch2HybridState Z I) : ℝ := by
  classical
  exact ch3ClassicalRead (fun z => if L.position z ∈ B then 1 else 0) ρ

theorem ch3_position_event_phase_blind {Z I : Type} [Fintype Z] [Fintype I]
    (L : Ch2Labels Z I) (B : Set SpaceCoordinates) (s : Z → I → ℂ)
    (hs : ∀ z i, ‖s z i‖ = 1) (ρ : Ch2HybridState Z I) :
    ch3PositionEvent L B (ch2RephaseState s hs ρ) = ch3PositionEvent L B ρ := by
  classical
  unfold ch3PositionEvent
  exact ch3_phase_blind_read _ s hs ρ

/-- 同じ古典的周辺確率のまま内部非対角成分が変わる例（第二章）。 -/
theorem ch3_internal_phase_invisible (b : ModelParameters) (p : SpatialMomenta)
    (E : EnergyVector) (hs : onFreeMassShell b p E) :
    (∀ z i, bornWeight (ch2Rephase ch2PairSign ch2PairAmplitude z) i =
      bornWeight (ch2PairAmplitude z) i) ∧
    (ch2AmplitudeDensity ch2PairAmplitude () 0 1).re ≠
      (ch2AmplitudeDensity (ch2Rephase ch2PairSign ch2PairAmplitude) () 0 1).re :=
  (ch2_pair_nontrivial b p E hs).2.2

/-! ## 3.2　古典的混合によるコヒーレンス生成の障害
ここでいう古典的混合は対角密度行列の確率的混合、または対角位相操作。
任意の量子的相互作用や測定装置まで排除するものではない。
-/

def Ch3Diagonal {I : Type} (A : Ch2Matrix I) : Prop := ∀ i j, i ≠ j → A i j = 0

theorem ch3_diagonal_mix {I : Type} (r : ℝ) (A B : Ch2Matrix I)
    (hA : Ch3Diagonal A) (hB : Ch3Diagonal B) : Ch3Diagonal (ch2MixMatrix r A B) := by
  intro i j hij
  simp [ch2MixMatrix, hA i j hij, hB i j hij]

theorem ch3_diagonal_rephase {I : Type} (s : I → ℂ) (A : Ch2Matrix I)
    (hA : Ch3Diagonal A) : Ch3Diagonal (ch2RephaseMatrix s A) := by
  intro i j hij
  simp [ch2RephaseMatrix, hA i j hij]

theorem ch3_diagonal_weighted_sum {I K : Type} [Fintype K]
    (w : K → ℝ) (A : K → Ch2Matrix I) (hA : ∀ k, Ch3Diagonal (A k)) :
    Ch3Diagonal (fun i j => ∑ k, (w k : ℂ) * A k i j) := by
  intro i j hij
  simp [fun k => hA k i j hij]

theorem ch3_pair_not_diagonal : ¬ Ch3Diagonal (ch2AmplitudeDensity ch2PairAmplitude ()) := by
  intro h
  have hz := h 0 1 (by decide)
  have hr := congrArg Complex.re hz
  rw [ch2_pair_coherence_before] at hr
  norm_num at hr

/-- 時間の古典確率分布を線形運動に移しただけでは静止時の位置分散は生成されない。 -/
def ch3Mean {K : Type} [Fintype K] (w x : K → ℝ) : ℝ := ∑ k, w k * x k

def ch3Variance {K : Type} [Fintype K] (w x : K → ℝ) : ℝ :=
  ∑ k, w k * (x k - ch3Mean w x)^2

theorem ch3_static_variance_zero {K : Type} [Fintype K] (w t : K → ℝ)
    (a : ℝ) (hw : ∑ k, w k = 1) :
    ch3Variance w (fun k => a + 0 * t k) = 0 := by
  have hm : ch3Mean w (fun k => a + 0 * t k) = a := by
    unfold ch3Mean
    simp only [zero_mul, add_zero]
    rw [← Finset.sum_mul, hw, one_mul]
  unfold ch3Variance
  rw [hm]
  simp

/-! ## 3.3　古典的観測量の可換性と共同測定 -/

/-- 各古典ラベルの実数値をスカラー倍として直接読むモデル。 -/
def ch3DirectRead {Z I : Type} (f : Z → ℝ) (u : Ch2BlockAmplitude Z I) :
    Ch2BlockAmplitude Z I := fun z i => (f z : ℂ) * u z i

theorem ch3_classical_commute {Z I : Type} (f g : Z → ℝ) (u : Ch2BlockAmplitude Z I) :
    ch3DirectRead f (ch3DirectRead g u) = ch3DirectRead g (ch3DirectRead f u) := by
  funext z i
  unfold ch3DirectRead
  ring

/-- 同じ古典分布を確率的に後処理する二つの観測。条件付き独立な結合を構成。 -/
def ch3JointRead {Z A B : Type} [Fintype Z] (p : Z → ℝ)
    (f : Z → A → ℝ) (g : Z → B → ℝ) (a : A) (b : B) : ℝ :=
  ∑ z, p z * f z a * g z b

theorem ch3_joint_read_nonneg {Z A B : Type} [Fintype Z] (p : Z → ℝ)
    (f : Z → A → ℝ) (g : Z → B → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hf : ∀ z a, 0 ≤ f z a) (hg : ∀ z b, 0 ≤ g z b) (a : A) (b : B) :
    0 ≤ ch3JointRead p f g a b := by
  unfold ch3JointRead
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (mul_nonneg (hp z) (hf z a)) (hg z b))

theorem ch3_joint_read_left {Z A B : Type} [Fintype Z] [Fintype B]
    (p : Z → ℝ) (f : Z → A → ℝ) (g : Z → B → ℝ)
    (hg : ∀ z, ∑ b, g z b = 1) (a : A) :
    (∑ b, ch3JointRead p f g a b) = ∑ z, p z * f z a := by
  unfold ch3JointRead
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum, hg z, mul_one]

theorem ch3_joint_read_right {Z A B : Type} [Fintype Z] [Fintype A]
    (p : Z → ℝ) (f : Z → A → ℝ) (g : Z → B → ℝ)
    (hf : ∀ z, ∑ a, f z a = 1) (b : B) :
    (∑ a, ch3JointRead p f g a b) = ∑ z, p z * g z b := by
  unfold ch3JointRead
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_mul, ← Finset.mul_sum, hf z, mul_one]

theorem ch3_joint_read_normalized {Z A B : Type} [Fintype Z] [Fintype A] [Fintype B]
    (p : Z → ℝ) (f : Z → A → ℝ) (g : Z → B → ℝ)
    (hp : ∑ z, p z = 1) (hf : ∀ z, ∑ a, f z a = 1)
    (hg : ∀ z, ∑ b, g z b = 1) :
    (∑ a, ∑ b, ch3JointRead p f g a b) = 1 := by
  simp_rw [ch3_joint_read_left p f g hg]
  rw [Finset.sum_comm]
  calc
    _ = ∑ z, p z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum, hf z, mul_one]
    _ = 1 := hp

/-- 物理的に構成した観測が単なる古典ラベル後処理であるかの比較仕様。 -/
def Ch3ClassicalPostprocess {Z I A : Type} [Fintype Z] [Fintype I] [Fintype A]
    (read : Ch2HybridState Z I → A → ℝ) : Prop :=
  ∃ f : Z → A → ℝ, (∀ z a, 0 ≤ f z a) ∧
    (∀ z, ∑ a, f z a = 1) ∧
    (∀ ρ a, read ρ a = ∑ z, ch2SpatialProbability ρ z * f z a)

/-- 二つの古典後処理が常に共同統計を持つ。非両立な鋭い量子測定との
    同一視には追加の測定同定が必要。共同可能性だけから一般POVMの可換性は従わない。 -/
theorem ch3_classical_postprocess_joint {Z I A B : Type}
    [Fintype Z] [Fintype I] [Fintype A] [Fintype B]
    (r : Ch2HybridState Z I → A → ℝ) (s : Ch2HybridState Z I → B → ℝ)
    (hr : Ch3ClassicalPostprocess r) (hs : Ch3ClassicalPostprocess s) :
    ∃ joint : Ch2HybridState Z I → A → B → ℝ,
      (∀ ρ a b, 0 ≤ joint ρ a b) ∧
      (∀ ρ, (∑ a, ∑ b, joint ρ a b) = 1) ∧
      (∀ ρ a, (∑ b, joint ρ a b) = r ρ a) ∧
      (∀ ρ b, (∑ a, joint ρ a b) = s ρ b) := by
  obtain ⟨f, hf0, hf1, hfr⟩ := hr
  obtain ⟨g, hg0, hg1, hgs⟩ := hs
  refine ⟨fun ρ => ch3JointRead (ch2SpatialProbability ρ) f g, ?_, ?_, ?_, ?_⟩
  · intro ρ a b
    exact ch3_joint_read_nonneg _ f g (ch2_spatial_nonneg ρ) hf0 hg0 a b
  · intro ρ
    exact ch3_joint_read_normalized _ f g (ch2_spatial_normalized ρ) hf1 hg1
  · intro ρ a
    rw [hfr ρ a]
    exact ch3_joint_read_left _ f g hg1 a
  · intro ρ b
    rw [hgs ρ b]
    exact ch3_joint_read_right _ f g hf1 b

/-! ## 3.4　有限次元の厳密な連続CCRの不可能性 -/

def ch3Commutator {I : Type} [Fintype I] (A B : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => ∑ k, (A i k * B k j - B i k * A k j)

/-- 実部だけでなく複素トレースそのものが零。 -/
theorem ch3_commutator_trace_zero {I : Type} [Fintype I] (A B : Ch2Matrix I) :
    (∑ i, ch3Commutator A B i i) = 0 := by
  have hswap : (∑ i, ∑ j, A i j * B j i) = ∑ i, ∑ j, B i j * A j i := by
    calc
      _ = ∑ j, ∑ i, A i j * B j i := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
  unfold ch3Commutator
  simp only [Finset.sum_sub_distrib]
  rw [hswap, sub_self]

theorem ch3_finite_ccr_impossible {I : Type} [Fintype I] [Nonempty I]
    (A B : Ch2Matrix I) (h : ℝ) (hh : h ≠ 0) :
    ¬ (∀ i, ch3Commutator A B i i = Complex.I * (h : ℂ)) := by
  intro hd
  have ht := ch3_commutator_trace_zero A B
  simp_rw [hd] at ht
  have hc : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α := I)))
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hprod : (Fintype.card I : ℂ) * (Complex.I * (h : ℂ)) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero Complex.I_ne_zero hh')
  apply hprod
  simpa [nsmul_eq_mul] using ht

theorem ch3_finite_physical_ccr_impossible {I : Type} [Fintype I] [Nonempty I]
    (b : ModelParameters) (A B : Ch2Matrix I) :
    ¬ (∀ i, ch3Commutator A B i i = Complex.I * (b.hbar : ℂ)) :=
  ch3_finite_ccr_impossible A B b.hbar (ne_of_gt b.hbar_pos)

/-! ## 3.5　正準自由度の線形次元障害
空間の三正準対を残った二内部正準対だけに線形かつ正準形式保存的に
埋め込む構成に限定する。抽象的Hilbert空間への任意の符号化の否定ではない。
-/

theorem ch3_dimension_bound (n m : ℕ)
    (F : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (J : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (hzero : ∀ y, K 0 y = 0)
    (hnd : ∀ x, (∀ y, J x y = 0) → x = 0)
    (hpres : ∀ x y, K (F x) (F y) = J x y) : n ≤ m := by
  have hinj : Function.Injective F := by
    intro x y hxy
    have hz : F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hxy0 : x - y = 0 := by
      apply hnd
      intro z
      rw [← hpres, hz, hzero]
    exact sub_eq_zero.mp hxy0
  simpa using (F.finrank_le_finrank_of_injective hinj)

def ch3Canonical6 (x y : Fin 6 → ℝ) : ℝ :=
  x 0 * y 3 + x 1 * y 4 + x 2 * y 5 - x 3 * y 0 - x 4 * y 1 - x 5 * y 2

theorem ch3_canonical6_nondegenerate (x : Fin 6 → ℝ)
    (h : ∀ y, ch3Canonical6 x y = 0) : x = 0 := by
  have h0 := h ![0, 0, 0, 1, 0, 0]
  have h1 := h ![0, 0, 0, 0, 1, 0]
  have h2 := h ![0, 0, 0, 0, 0, 1]
  have h3 := h ![1, 0, 0, 0, 0, 0]
  have h4 := h ![0, 1, 0, 0, 0, 0]
  have h5 := h ![0, 0, 1, 0, 0, 0]
  norm_num [ch3Canonical6] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem ch3_two_pairs_not_three
    (F : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (hzero : ∀ y, K 0 y = 0) :
    ¬ (∀ x y, K (F x) (F y) = ch3Canonical6 x y) := by
  intro hp
  have hd := ch3_dimension_bound 6 4 F ch3Canonical6 K hzero ch3_canonical6_nondegenerate hp
  omega

/-! ## 3.6　有限Weyl関係三組の容量下限
まず同時固有値軌道を構成し、異なる固有値の直交性から線形独立性を得る。
原始N乗根の性質は k↦ζ^k (0≤k<N) の単射性として明示する。
一般の可換ユニタリ族に対する共通固有ベクトルの存在定理はここでは入力条件。
-/

def ch3Iter {H : Type} (V : H → H) : ℕ → H → H
  | 0, v => v
  | n+1, v => V (ch3Iter V n v)

theorem ch3_iter_ne_zero {H : Type} [AddCommGroup H] [Module ℂ H]
    (V : H →ₗ[ℂ] H) (hV : Function.Injective V) (n : ℕ) (v : H) (hv : v ≠ 0) :
    ch3Iter V n v ≠ 0 := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro h
    apply ih
    apply hV
    simpa only [ch3Iter, map_zero] using h

theorem ch3_iter_eigen {H : Type} [AddCommGroup H] [Module ℂ H]
    (U V : H →ₗ[ℂ] H) (ξ eig : ℂ)
    (hUV : ∀ x, U (V x) = ξ • V (U x)) (v : H) (hv : U v = eig • v) (n : ℕ) :
    U (ch3Iter V n v) = (ξ^n * eig) • ch3Iter V n v := by
  induction n with
  | zero => simpa only [ch3Iter, pow_zero, one_mul] using hv
  | succ n ih =>
    change U (V (ch3Iter V n v)) = (ξ^(n+1) * eig) • V (ch3Iter V n v)
    rw [hUV, ih, map_smul, smul_smul]
    congr 1
    ring

def ch3WeylOrbit {H : Type} [AddCommGroup H] [Module ℂ H] {N : ℕ}
    (V : Fin 3 → H →ₗ[ℂ] H) (v : H) (k : Fin 3 → Fin N) : H :=
  ch3Iter (V 2) (k 2).val
    (ch3Iter (V 1) (k 1).val (ch3Iter (V 0) (k 0).val v))

theorem ch3_orbit_ne_zero {H : Type} [AddCommGroup H] [Module ℂ H] {N : ℕ}
    (V : Fin 3 → H →ₗ[ℂ] H) (hV : ∀ i, Function.Injective (V i))
    (v : H) (hv : v ≠ 0) (k : Fin 3 → Fin N) : ch3WeylOrbit V v k ≠ 0 := by
  unfold ch3WeylOrbit
  apply ch3_iter_ne_zero _ (hV 2)
  apply ch3_iter_ne_zero _ (hV 1)
  exact ch3_iter_ne_zero _ (hV 0) _ _ hv

theorem ch3_orbit_eigen {H : Type} [AddCommGroup H] [Module ℂ H] {N : ℕ}
    (U V : Fin 3 → H →ₗ[ℂ] H) (ζ : ℂ) (eig : Fin 3 → ℂ)
    (hUV : ∀ i j x, U i (V j x) = (if i = j then ζ else 1) • V j (U i x))
    (v : H) (hv : ∀ i, U i v = eig i • v) (k : Fin 3 → Fin N) (i : Fin 3) :
    U i (ch3WeylOrbit V v k) = (ζ^(k i).val * eig i) • ch3WeylOrbit V v k := by
  let v0 := ch3Iter (V 0) (k 0).val v
  let v1 := ch3Iter (V 1) (k 1).val v0
  let a0 := (if i = 0 then ζ else 1) ^ (k 0).val * eig i
  let a1 := (if i = 1 then ζ else 1) ^ (k 1).val * a0
  have h0 : U i v0 = a0 • v0 :=
    ch3_iter_eigen (U i) (V 0) _ _ (hUV i 0) v (hv i) _
  have h1 : U i v1 = a1 • v1 :=
    ch3_iter_eigen (U i) (V 1) _ _ (hUV i 1) v0 h0 _
  have h2 := ch3_iter_eigen (U i) (V 2) _ _ (hUV i 2) v1 h1 (k 2).val
  have he : (if i = 2 then ζ else 1)^ (k 2).val * a1 = ζ^(k i).val * eig i := by
    fin_cases i <;> norm_num [a1, a0]
  rw [he] at h2
  exact h2

/-- 内積を保つ演算子の異なる単位絶対値の固有値に属するベクトルは直交。 -/
theorem ch3_unitary_eigen_orthogonal {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H →ₗ[ℂ] H)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (x y : H) (a b : ℂ) (ha : ‖a‖ = 1) (hab : a ≠ b)
    (hx : U x = a • x) (hy : U y = b • y) : inner ℂ x y = 0 := by
  have h := hU x y
  rw [hx, hy, inner_smul_left, inner_smul_right] at h
  change star a * (b * inner ℂ x y) = inner ℂ x y at h
  have haa : a * star a = 1 := by
    rw [ch2_mul_star_self, ha] <;> norm_num
  have hm : (b - a) * inner ℂ x y = 0 := by
    calc
      _ = b * inner ℂ x y - a * inner ℂ x y := by ring
      _ = a * (star a * (b * inner ℂ x y)) - a * inner ℂ x y := by
        rw [← mul_assoc, haa, one_mul]
      _ = 0 := by rw [h, sub_self]
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (Ne.symm hab))

/-- 共通非零固有ベクトルと三方向のWeyl交差関係から N^3 本の直交ベクトル。
    U の内積保存、V の単射、固有値の単位絶対値、位相冪の単射性を明示する。 -/
theorem ch3_weyl_capacity {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    (N : ℕ) (U V : Fin 3 → H →ₗ[ℂ] H)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hprim : Function.Injective (fun k : Fin N => ζ^k.val))
    (hU : ∀ i x y, inner ℂ (U i x) (U i y) = inner ℂ x y)
    (hV : ∀ i, Function.Injective (V i))
    (hUV : ∀ i j x,
      U i (V j x) = (if i = j then ζ else 1) • V j (U i x))
    (v : H) (hv : v ≠ 0)
    (eig : Fin 3 → ℂ)
    (hunit : ∀ i, ‖eig i‖ = 1)
    (heig : ∀ i, U i v = eig i • v) :
    N^3 ≤ Module.finrank ℂ H := by
  have ho : Pairwise (fun k l : Fin 3 → Fin N =>
      inner ℂ (ch3WeylOrbit V v k) (ch3WeylOrbit V v l) = 0) := by
    intro k l hkl
    have hex : ∃ i, k i ≠ l i := by
      by_contra hn
      apply hkl
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hne : ζ^(k i).val * eig i ≠
        ζ^(l i).val * eig i := by
      intro he
      have hl : eig i ≠ 0 := by
        intro hz
        have hn := hunit i
        rw [hz, norm_zero] at hn
        norm_num at hn
      exact hi (hprim (mul_right_cancel₀ hl he))
    have hn : ‖ζ^(k i).val * eig i‖ = 1 := by
      rw [norm_mul, norm_pow, hζ, hunit i, one_pow, mul_one]
    exact ch3_unitary_eigen_orthogonal (U i) (hU i) _ _ _ _ hn hne
      (ch3_orbit_eigen U V ζ eig hUV v heig k i)
      (ch3_orbit_eigen U V ζ eig hUV v heig l i)
  have hli : LinearIndependent ℂ
      (ch3WeylOrbit V v : (Fin 3 → Fin N) → H) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (ch3_orbit_ne_zero V hV v hv) ho
  have hdim := hli.fintype_card_le_finrank
  simpa [Fintype.card_fun] using hdim

/-- 同じ N で N×N 内部格子だけを用いる場合の容量障害。 -/
theorem ch3_square_capacity_insufficient
    (N : ℕ) (hN : 2 ≤ N) :
    ¬ N^3 ≤ N^2 := by
  intro h
  have hp : 0 < N^2 := pow_pos (by omega) _
  have hlt : N^2 < N^2 * N := by
    calc
      N^2 = N^2 * 1 := by ring
      _ < N^2 * N :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp
  have hlt' : N^2 < N^3 := by
    calc
      N^2 < N^2 * N := hlt
      _ = N^3 := (pow_succ N 2).symm
  exact (not_le_of_gt hlt') h

/-! ## 3.7　時計の限界と位相対応の非一意性 -/

theorem ch3_periodic_clock_not_strictMono (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hp : ∀ t, f (t + L) = f t) : ¬ StrictMono f := by
  intro hm
  have hlt := hm hL
  have h := hp 0
  simp only [zero_add] at h
  linarith

/-- 単調かつ周期的な時計は各一周期の区間内で定数。 -/
theorem ch3_periodic_mono_interval (f : ℝ → ℝ) (L t s : ℝ)
    (hm : Monotone f) (hp : ∀ t, f (t + L) = f t)
    (ht : t ≤ s) (hs : s ≤ t + L) : f s = f t := by
  apply le_antisymm
  · calc
      f s ≤ f (t + L) := hm hs
      _ = f t := hp t
  · exact hm ht

/-- 固定時計方向 n=E のとき、同時刻の変位による単一モード位相は零。 -/
theorem ch3_aligned_clock_phase_zero (b : ModelParameters) (E T dT : Vec3)
    (hs : clockProjection E (T + dT) = clockProjection E T) : temporalPhase b E dT = 0 := by
  unfold clockProjection at hs
  rw [dot3_add_right] at hs
  have hd : dot3 E dT = 0 := by linarith
  simp [temporalPhase, hd]

theorem ch3_aligned_clock_no_transfer (E p : Vec3) (F : Vec3 → Vec3)
    (hc : ∀ dx, dot3 E (F dx) = 0) (dx : Vec3) (hp : dot3 p dx ≠ 0) :
    ¬ PhaseTransferGoal p E F := by
  intro h
  have hx := h dx
  rw [hc dx, neg_zero] at hx
  exact hp hx.symm

/-- 位相一致は横方向の変位を拘束しない。 -/
theorem ch3_transverse_freedom (p E : Vec3) (F W : Vec3 → Vec3)
    (hc : PhaseTransferGoal p E F) (hw : ∀ dx, dot3 E (W dx) = 0) :
    PhaseTransferGoal p E (fun dx => F dx + W dx) := by
  intro dx
  rw [dot3_add_right, hw dx, add_zero]
  exact hc dx

/-- 位相の代数的一致だけなら一次元時間でも可能。物理的時計・並進の構成ではない。 -/
theorem ch3_scalar_phase_suffices (E : ℝ) (hE : E ≠ 0) (p : Vec3) :
    ∃ F : Vec3 → ℝ, ∀ dx, -E * F dx = dot3 p dx := by
  refine ⟨fun dx => -dot3 p dx / E, ?_⟩
  intro dx
  field_simp [hE]
  <;> ring

/-! ## 3.8　保存則による状態変換の非一意性 -/

/-- モードの値 q の期待値。非対角観測量一般とは区別する。 -/
def ch3DiagonalCharge {Z I : Type} [Fintype Z] [Fintype I]
    (q : Z → I → ℝ) (u : Ch2BlockAmplitude Z I) : ℝ :=
  ∑ z, ∑ i, q z i * bornWeight (u z) i

theorem ch3_rephase_charge {Z I : Type} [Fintype Z] [Fintype I]
    (q : Z → I → ℝ) (s : Z → I → ℂ) (hs : ∀ z i, ‖s z i‖ = 1)
    (u : Ch2BlockAmplitude Z I) : ch3DiagonalCharge q (ch2Rephase s u) = ch3DiagonalCharge q u := by
  unfold ch3DiagonalCharge
  simp_rw [ch2_rephase_bornWeight s hs u]

/-- すべての対角的共役量統計と自由質量殻を保つ二つの候補操作（恒等・位相反転）
    が同じ物理入力に異なる内部密度行列を与える。保存則は力学を一意に定めない。 -/
theorem ch3_conservation_not_unique (b : ModelParameters) (p : SpatialMomenta)
    (E : EnergyVector) (hs : onFreeMassShell b p E) :
    ∃ u v : Ch2BlockAmplitude Unit (Fin 2),
      Ch2AmplitudePhysical (ch2Allowed b (ch2PairLabels p E)) u ∧
      Ch2AmplitudePhysical (ch2Allowed b (ch2PairLabels p E)) v ∧
      (∀ q, ch3DiagonalCharge q u = ch3DiagonalCharge q v) ∧
      ch2AmplitudeDensity u ≠ ch2AmplitudeDensity v := by
  refine ⟨ch2PairAmplitude, ch2Rephase ch2PairSign ch2PairAmplitude,
    ch2_pair_physical b p E hs,
    ch2_rephase_physical _ ch2PairSign ch2_pairSign_norm _ (ch2_pair_physical b p E hs), ?_, ?_⟩
  · intro q
    exact (ch3_rephase_charge q ch2PairSign ch2_pairSign_norm ch2PairAmplitude).symm
  · intro h
    have hr := congrArg (fun A : Ch2Density Unit (Fin 2) => (A () 0 1).re) h
    exact (ch2_pair_nontrivial b p E hs).2.2.2 hr

/-! ## 3.9　統合：制限された模型の再現不能性
統合定理は古典ラベルの直接読出し、有限CCR、線形正準埋込みの三障害を
同時に記録する。追加の物理構造を採用する際はどの制限を変更したか監査する。
-/

theorem ch03_obstruction_certificate (b : ModelParameters)
    (Z I : Type) [Fintype Z] [Fintype I] [Nonempty I] :
    (∀ f : Z → ℝ, ∀ s : Z → I → ℂ, ∀ hs : (∀ z i, ‖s z i‖ = 1),
      ∀ ρ : Ch2HybridState Z I,
        ch3ClassicalRead f (ch2RephaseState s hs ρ) = ch3ClassicalRead f ρ) ∧
    (∀ f g : Z → ℝ, ∀ u : Ch2BlockAmplitude Z I,
        ch3DirectRead f (ch3DirectRead g u) = ch3DirectRead g (ch3DirectRead f u)) ∧
    (∀ A B : Ch2Matrix I, ¬ (∀ i, ch3Commutator A B i i = Complex.I * (b.hbar : ℂ))) ∧
    (∀ F : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      ∀ K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ, (∀ y, K 0 y = 0) →
        ¬ (∀ x y, K (F x) (F y) = ch3Canonical6 x y)) := by
  exact ⟨ch3_phase_blind_read, ch3_classical_commute,
    ch3_finite_physical_ccr_impossible b, ch3_two_pairs_not_three⟩

/-! ## 3.10　公理依存監査
以下は実行時に確認するための命令。物理仮定は定理の引数・定義にも含まれる。
-/

#print axioms ch3_phase_blind_read
#print axioms ch3_position_event_phase_blind
#print axioms ch3_internal_phase_invisible
#print axioms ch3_diagonal_weighted_sum
#print axioms ch3_pair_not_diagonal
#print axioms ch3_static_variance_zero
#print axioms ch3_classical_commute
#print axioms ch3_classical_postprocess_joint
#print axioms ch3_commutator_trace_zero
#print axioms ch3_finite_ccr_impossible
#print axioms ch3_dimension_bound
#print axioms ch3_two_pairs_not_three
#print axioms ch3_orbit_eigen
#print axioms ch3_unitary_eigen_orthogonal
#print axioms ch3_weyl_capacity
#print axioms ch3_square_capacity_insufficient
#print axioms ch3_periodic_clock_not_strictMono
#print axioms ch3_aligned_clock_no_transfer
#print axioms ch3_transverse_freedom
#print axioms ch3_scalar_phase_suffices
#print axioms ch3_conservation_not_unique
#print axioms ch03_obstruction_certificate

end TemporalReconstruction
