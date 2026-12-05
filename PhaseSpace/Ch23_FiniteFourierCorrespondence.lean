module

public import PhaseSpace.Ch22_ObservationalIdentifiability

/-!
# 第二十三章　有限Fourier変換と状態表現の対応

Lean 4.37.0-rc1 / 対応 Mathlib を想定。実コンパイル未確認。
第4章の周期格子・原始根、第5章の行列作用、第9章のシフト、
第22章の位置確率保存の分類を再利用する。

N=n+1, G=(Fin N)^d。d=3 が本研究の三方向比較格子。
入力側・出力側は同じ添字集合を持つ別の比較表示である。
量子的不確定性の根源的帰属先をどちらかに限定しない。

Fourier 核を具体的に定義し、列直交性、逆変換、内積保存、
位相乗算と巡回並進の対応を導く。較正済み位置確率を全準備状態で
再現する別の行列との違いを第22章によって分類する。
全状態を準備可能とする比較クラスであり、質量殻による部分空間、
保存量の物理的同定、計量の力学、履歴統計、連続極限は扱わない。

実行：lake build +PhaseSpace.Ch23_FiniteFourierCorrespondence
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators

namespace TemporalReconstruction

/-! ## 23.1　任意の有限方向数の Fourier 核 -/

/-- 積表示は ζ^(Σ_a j_a k_a) と同じ。符号は正指数。 -/
def ch23Character (d n : ℕ) (j k : Ch4Grid d n) : ℂ :=
  ∏ a : Fin d, ch4Root n ^ ((j a).val * (k a).val)

def ch23Scale (d n : ℕ) : ℝ :=
  (Real.sqrt ((Fintype.card (Ch4Grid d n) : ℕ) : ℝ))⁻¹

def ch23FourierMatrix (d n : ℕ) : Ch2Matrix (Ch4Grid d n) :=
  fun j k => (ch23Scale d n : ℂ) * ch23Character d n j k

def ch23Fourier (d n : ℕ) : TemporalAmplitude (Ch4Grid d n) →
    TemporalAmplitude (Ch4Grid d n) := ch5Apply (ch23FourierMatrix d n)

def ch23FourierLinear (d n : ℕ) : TemporalAmplitude (Ch4Grid d n) →ₗ[ℂ]
    TemporalAmplitude (Ch4Grid d n) := ch5ApplyLinear (ch23FourierMatrix d n)

theorem ch23_card_pos (d n : ℕ) : 0 < Fintype.card (Ch4Grid d n) := by
  rw [ch4_grid_card]
  positivity

theorem ch23_scale_square (d n : ℕ) :
    ch23Scale d n ^ 2 * (Fintype.card (Ch4Grid d n) : ℝ) = 1 := by
  let N : ℝ := Fintype.card (Ch4Grid d n)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast ch23_card_pos d n
  change (Real.sqrt N)⁻¹ ^ 2 * N = 1
  rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ (ne_of_gt hN)]

theorem ch23_scale_pos (d n : ℕ) : 0 < ch23Scale d n := by
  unfold ch23Scale
  have hN : 0 < (Fintype.card (Ch4Grid d n) : ℝ) := by
    exact_mod_cast ch23_card_pos d n
  exact inv_pos.mpr (Real.sqrt_pos.2 hN)

theorem ch23_character_symm (d n : ℕ) (j k : Ch4Grid d n) :
    ch23Character d n j k = ch23Character d n k j := by
  unfold ch23Character
  apply Finset.prod_congr rfl
  intro a _
  rw [Nat.mul_comm (j a).val (k a).val]

theorem ch23_character_norm (d n : ℕ) (j k : Ch4Grid d n) :
    ‖ch23Character d n j k‖ = 1 := by
  classical
  unfold ch23Character
  rw [norm_prod]
  simp [norm_pow, ch4_root_norm]

theorem ch23_matrix_symm (d n : ℕ) (j k : Ch4Grid d n) :
    ch23FourierMatrix d n j k = ch23FourierMatrix d n k j := by
  unfold ch23FourierMatrix
  rw [ch23_character_symm d n j k]

theorem ch23_matrix_ne_zero (d n : ℕ) (j k : Ch4Grid d n) :
    ch23FourierMatrix d n j k ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (ne_of_gt (ch23_scale_pos d n))
  · intro h
    have hn := ch23_character_norm d n j k
    rw [h, norm_zero] at hn
    norm_num at hn

/-- 独立に定義した巡回シフトによる Fourier 指標の変化。 -/
theorem ch23_character_move (d n : ℕ) (a : Fin d) (j k : Ch4Grid d n) :
    ch23Character d n (ch4GridMove a j) k =
      ch4Root n ^ (k a).val * ch23Character d n j k := by
  classical
  let r := ch4Root n
  have he (b : Fin d) : r ^ ((ch4GridMove a j b).val * (k b).val) =
      (if b = a then r ^ (k b).val else 1) * r ^ ((j b).val * (k b).val) := by
    by_cases h : b = a
    · subst b
      simp only [ch4GridMove, eq_self, ite_true]
      rw [Nat.mul_comm ((finRotate (n + 1)) (j a)).val (k a).val,
        pow_mul,
        ch4_rotate_power _ (ch4_fourier_root_pow n (k a)) (j a),
        ← pow_mul, Nat.mul_comm (k a).val (j a).val]
    · simp [ch4GridMove, h]
  change (∏ b : Fin d, r ^ ((ch4GridMove a j b).val * (k b).val)) =
    r ^ (k a).val * ∏ b : Fin d, r ^ ((j b).val * (k b).val)
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

theorem ch23_matrix_move (d n : ℕ) (a : Fin d) (j k : Ch4Grid d n) :
    ch23FourierMatrix d n (ch4GridMove a j) k =
      ch4Root n ^ (k a).val * ch23FourierMatrix d n j k := by
  unfold ch23FourierMatrix
  rw [ch23_character_move]
  ring

/-! ## 23.2　列直交性：異なる巡回シフト固有値を利用する -/

def ch23Column (d n : ℕ) (k : Ch4Grid d n) : TemporalAmplitude (Ch4Grid d n) :=
  fun j => ch23FourierMatrix d n j k

theorem ch23_column_norm (d n : ℕ) (k : Ch4Grid d n) :
    temporalInner (ch23Column d n k) (ch23Column d n k) = 1 := by
  have hs : (ch23Scale d n : ℂ) * star (ch23Scale d n : ℂ) *
      (Fintype.card (Ch4Grid d n) : ℂ) = 1 := by
    have hstar : star (ch23Scale d n : ℂ) = (ch23Scale d n : ℂ) := by simp
    rw [hstar, ← pow_two]
    exact_mod_cast ch23_scale_square d n
  unfold temporalInner
  calc
    _ = ∑ _j : Ch4Grid d n, (ch23Scale d n : ℂ) * star (ch23Scale d n : ℂ) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [ch23Column, ch23FourierMatrix, star_mul]
      have h : ch23Character d n j k * star (ch23Character d n j k) = 1 := by
        rw [ch2_mul_star_self, ch23_character_norm]
        norm_num
      calc
        _ = ((ch23Scale d n : ℂ) * star (ch23Scale d n : ℂ)) *
          (ch23Character d n j k * star (ch23Character d n j k)) := by ring
        _ = _ := by rw [h, mul_one]
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      exact hs

theorem ch23_column_orthogonal (d n : ℕ) (k l : Ch4Grid d n) (hkl : k ≠ l) :
    temporalInner (ch23Column d n k) (ch23Column d n l) = 0 := by
  classical
  have ha : ∃ a : Fin d, k a ≠ l a := by
    by_contra h
    apply hkl
    funext a
    by_contra ha
    exact h ⟨a, ha⟩
  obtain ⟨a, ha⟩ := ha
  let r := ch4Root n ^ (k a).val
  let s := ch4Root n ^ (l a).val
  let z := temporalInner (ch23Column d n k) (ch23Column d n l)
  have hr : ‖r‖ = 1 := ch4_fourier_root_norm n (k a)
  have hrs : r ≠ s := fun h => ha (ch4_root_powers_injective n h)
  have hu : r * star r = 1 := by rw [ch2_mul_star_self, hr]; norm_num
  have hfac : star r * s ≠ 1 := by
    intro h
    apply hrs
    calc
      r = r * (star r * s) := by rw [h, mul_one]
      _ = (r * star r) * s := by ring
      _ = s := by rw [hu, one_mul]
  have he : (star r * s) * z = z := by
    calc
      _ = temporalInner (ch4GridShift a (ch23Column d n k))
          (ch4GridShift a (ch23Column d n l)) := by
        unfold z temporalInner
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [ch4GridShift, ch23Column, ch23_matrix_move, star_mul]
        dsimp [r, s]
        ring
      _ = z := ch9_grid_shift_inner a _ _
  have hz : (star r * s - 1) * z = 0 := by rw [sub_mul, he, one_mul, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hfac)

/-- Gram 行列が恒等行列となる。 -/
theorem ch23_gram (d n : ℕ) (i j : Ch4Grid d n) :
    (∑ k : Ch4Grid d n, star (ch23FourierMatrix d n k i) *
      ch23FourierMatrix d n k j) =
        if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simpa [temporalInner, ch23Column] using
      ch23_column_norm d n i
  · simpa [temporalInner, ch23Column, h] using
      ch23_column_orthogonal d n i j h

/-! ## 23.3　逆変換・内積保存 -/

/-- 共役転置を後続章の保存量・instrument の移送でも再利用する。 -/
def ch23Adjoint {I : Type} (A : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => star (A j i)

def ch23Inverse (d n : ℕ) : TemporalAmplitude (Ch4Grid d n) →
    TemporalAmplitude (Ch4Grid d n) := ch5Apply (ch23Adjoint (ch23FourierMatrix d n))

/-- 有限行列の積を明示する。既存 ch5Apply の合成と整合する。 -/
def ch23Compose {I : Type} [Fintype I] (A B : Ch2Matrix I) : Ch2Matrix I :=
  fun i j => ∑ k, A i k * B k j

theorem ch23_apply_compose {I : Type} [Fintype I] (A B : Ch2Matrix I)
    (u : TemporalAmplitude I) :
    ch5Apply (ch23Compose A B) u = ch5Apply A (ch5Apply B u) := by
  classical
  funext i
  unfold ch5Apply ch23Compose
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

def ch23Identity {I : Type} : Ch2Matrix I := by
  classical
  exact fun i j => if i = j then 1 else 0

theorem ch23_apply_identity {I : Type} [Fintype I] (u : TemporalAmplitude I) :
    ch5Apply ch23Identity u = u := by
  classical
  funext i
  change (∑ j : I, ch23Identity i j * u j) = u i
  calc
    _ = ∑ j : I, if j = i then u i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [ch23Identity]
      · simp [ch23Identity, h, Ne.symm h]
    _ = _ := by simp

theorem ch23_adjoint_left (d n : ℕ) :
    ch23Compose (ch23Adjoint (ch23FourierMatrix d n))
      (ch23FourierMatrix d n) =
      ch23Identity := by
  classical
  funext i j
  unfold ch23Compose ch23Adjoint ch23Identity
  have hg := ch23_gram d n i j
  by_cases h : i = j
  · simpa [h] using hg
  · simpa [h] using hg

theorem ch23_adjoint_right (d n : ℕ) :
    ch23Compose (ch23FourierMatrix d n) (ch23Adjoint (ch23FourierMatrix d n)) =
      ch23Identity := by
  classical
  funext i j
  unfold ch23Compose ch23Adjoint ch23Identity
  calc
    _ = ∑ k : Ch4Grid d n, star (ch23FourierMatrix d n k j) *
        ch23FourierMatrix d n k i := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ch23_matrix_symm d n i k, ch23_matrix_symm d n k j, mul_comm]
    _ = _ := by rw [ch23_gram]; simp [eq_comm]

theorem ch23_inverse_fourier (d n : ℕ) (u : TemporalAmplitude (Ch4Grid d n)) :
    ch23Inverse d n (ch23Fourier d n u) = u := by
  unfold ch23Inverse ch23Fourier
  rw [← ch23_apply_compose, ch23_adjoint_left, ch23_apply_identity]

theorem ch23_fourier_inverse (d n : ℕ) (u : TemporalAmplitude (Ch4Grid d n)) :
    ch23Fourier d n (ch23Inverse d n u) = u := by
  unfold ch23Inverse ch23Fourier
  rw [← ch23_apply_compose, ch23_adjoint_right, ch23_apply_identity]

/-- 有限内積に関する共役転置の定義との整合。 -/
theorem ch23_adjoint_inner {I : Type} [Fintype I] (A : Ch2Matrix I)
    (u v : TemporalAmplitude I) :
    temporalInner (ch5Apply A u) v = temporalInner u (ch5Apply (ch23Adjoint A) v) := by
  classical
  unfold temporalInner ch5Apply ch23Adjoint
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ch23_fourier_inner (d n : ℕ) : Ch5InnerPreserving (ch23Fourier d n) := by
  intro u v
  calc
    _ = temporalInner u (ch23Inverse d n (ch23Fourier d n v)) :=
      ch23_adjoint_inner (ch23FourierMatrix d n) u (ch23Fourier d n v)
    _ = _ := by rw [ch23_inverse_fourier]

theorem ch23_fourier_weight (d n : ℕ) (u : TemporalAmplitude (Ch4Grid d n)) :
    totalWeight (ch23Fourier d n u) = totalWeight u :=
  ch5_innerPreserving_weight _ (ch23_fourier_inner d n) u

theorem ch23_fourier_normalized (d n : ℕ) (u : TemporalAmplitude (Ch4Grid d n)) :
    IsNormalized (ch23Fourier d n u) ↔ IsNormalized u := by
  unfold IsNormalized
  rw [ch23_fourier_weight]

/-- 逆写像を持つ具体的な有限状態対応。 -/
def ch23FourierEquiv (d n : ℕ) : TemporalAmplitude (Ch4Grid d n) ≃
    TemporalAmplitude (Ch4Grid d n) where
  toFun := ch23Fourier d n
  invFun := ch23Inverse d n
  left_inv := ch23_inverse_fourier d n
  right_inv := ch23_fourier_inverse d n

/-! ## 23.4　独立に定義した位相乗算・巡回並進との対応 -/

theorem ch23_fourier_modulate (d n : ℕ) (a : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch23Fourier d n (ch4GridModulate (ch4Root n) a u) =
      ch4GridShift a (ch23Fourier d n u) := by
  funext j
  unfold ch23Fourier ch5Apply ch4GridShift ch4GridModulate
  apply Finset.sum_congr rfl
  intro k _
  rw [ch23_matrix_move]
  ring

/-- 入力側の巡回移動は出力側では逆位相乗算になる（正指数の規約）。 -/
theorem ch23_fourier_shift (d n : ℕ) (a : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch23Fourier d n (ch4GridShift a u) =
      ch4GridModulate (star (ch4Root n)) a (ch23Fourier d n u) := by
  classical
  funext j
  let r := ch4Root n ^ (j a).val
  have hr : ‖r‖ = 1 := ch4_fourier_root_norm n (j a)
  have hu : star r * r = 1 := by rw [mul_comm, ch2_mul_star_self, hr]; norm_num
  have hm (k : Ch4Grid d n) : ch23FourierMatrix d n j (ch4GridMove a k) =
      r * ch23FourierMatrix d n j k := by
    rw [ch23_matrix_symm d n j (ch4GridMove a k), ch23_matrix_move,
      ch23_matrix_symm d n k j]
  change (∑ k : Ch4Grid d n, ch23FourierMatrix d n j k * u (ch4GridMove a k)) =
    star (ch4Root n) ^ (j a).val * ∑ k : Ch4Grid d n, ch23FourierMatrix d n j k * u k
  rw [← star_pow, Finset.mul_sum]
  change _ = ∑ k : Ch4Grid d n, star r * (ch23FourierMatrix d n j k * u k)
  calc
    _ = ∑ k : Ch4Grid d n, star r * (ch23FourierMatrix d n j (ch4GridMove a k) *
          u (ch4GridMove a k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hm]
      calc
        _ = (star r * r) * (ch23FourierMatrix d n j k * u (ch4GridMove a k)) := by
          rw [hu, one_mul]
        _ = _ := by ring
    _ = _ := (ch9GridPermutation (n:=n) a).bijective.sum_comp
      (fun k => star r * (ch23FourierMatrix d n j k * u k))

/-- 比較表示の Weyl 関係は Fourier 対応でも保たれる。 -/
theorem ch23_fourier_weyl (d n : ℕ) (a b : Fin d)
    (u : TemporalAmplitude (Ch4Grid d n)) :
    ch4GridShift a (ch4GridModulate (ch4Root n) b (ch23Fourier d n u)) =
      fun j => (if a = b then ch4Root n else 1) *
        ch4GridModulate (ch4Root n) b (ch23Fourier d n (ch4GridModulate (ch4Root n) a u)) j := by
  rw [ch4_grid_weyl (ch4Root n) (ch4_root_pow n)]
  rw [ch23_fourier_modulate]

/-! ## 23.5　較正された位置測定から状態対応をどこまで決められるか
第22章の分類を別の比較表示 W' に適用する。全規格化準備が必要。
同一の loc を使用し、物理検出器の較正はここで導出しない。 -/

/-- Fourier と同じ全位置確率を与える任意の行列は、出力位相を掛けた
    Fourier 行列作用に限られる。ユニタリ性を B に先に仮定しない。 -/
theorem ch23_position_correspondence {X : Type} (d n : ℕ)
    (loc : Ch4Grid d n → X) (hloc : Function.Injective loc)
    (B : Ch2Matrix (Ch4Grid d n)) :
    (∀ u, IsNormalized u → Ch22PositionSame loc (ch5Apply B u) (ch23Fourier d n u)) ↔
    ∃ g : Ch4Grid d n → ℂ, (∀ j, ‖g j‖ = 1) ∧
      ∀ u, ch5Apply B u = ch22PhaseAction g (ch23Fourier d n u) := by
  constructor
  · intro h
    let D := ch23Compose B (ch23Adjoint (ch23FourierMatrix d n))
    have hd : Ch22PositionBlind loc D := by
      intro v hv
      have hv' : IsNormalized (ch23Inverse d n v) := by
        apply (ch23_fourier_normalized d n _).mp
        rwa [ch23_fourier_inverse]
      have he := h (ch23Inverse d n v) hv'
      rw [ch23_fourier_inverse] at he
      change Ch22PositionSame loc (ch5Apply (ch23Compose B
        (ch23Adjoint (ch23FourierMatrix d n))) v) v
      rw [ch23_apply_compose]
      exact he
    have hD := (ch22_position_iff_diagonal loc hloc D).mp hd
    refine ⟨fun j => D j j, hD.2, ?_⟩
    intro u
    have he := ch22_diagonal_apply D hD.1 (ch23Fourier d n u)
    change ch5Apply (ch23Compose B (ch23Adjoint (ch23FourierMatrix d n)))
      (ch23Fourier d n u) = _ at he
    rw [ch23_apply_compose] at he
    change ch5Apply B (ch23Inverse d n (ch23Fourier d n u)) = _ at he
    rwa [ch23_inverse_fourier] at he
  · rintro ⟨g, hg, h⟩ u _
    rw [h u]
    exact ch22_phase_position loc g hg _

/-- 独立に固定した作用族が全位置を結び、W と B が同じ入力作用を
    intertwine する場合、出力位相は定数になる。
    transitive は追加条件。確率だけの共変性とは異なる。 -/
theorem ch23_global_correspondence {X J : Type} (d n : ℕ)
    (loc : Ch4Grid d n → X) (hloc : Function.Injective loc)
    (B : Ch2Matrix (Ch4Grid d n))
    (V : J → TemporalAmplitude (Ch4Grid d n) → TemporalAmplitude (Ch4Grid d n))
    (σ : J → Ch4Grid d n → Ch4Grid d n)
    (hp : ∀ u, IsNormalized u → Ch22PositionSame loc (ch5Apply B u) (ch23Fourier d n u))
    (hW : ∀ a u, ch23Fourier d n (V a u) = ch9Pull (σ a) (ch23Fourier d n u))
    (hB : ∀ a u, ch5Apply B (V a u) = ch9Pull (σ a) (ch5Apply B u))
    (ht : ∀ i j, ∃ a, σ a i = j) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u j, ch5Apply B u j = c * ch23Fourier d n u j := by
  obtain ⟨g, hg, h⟩ := (ch23_position_correspondence d n loc hloc B).mp hp
  have hc : ∀ a v, ch9Pull (σ a) (ch22PhaseAction g v) =
      ch22PhaseAction g (ch9Pull (σ a) v) := by
    intro a v
    let u := ch23Inverse d n v
    have huv : ch23Fourier d n u = v := ch23_fourier_inverse d n v
    calc
      _ = ch9Pull (σ a) (ch5Apply B u) := by rw [h u, huv]
      _ = ch5Apply B (V a u) := (hB a u).symm
      _ = _ := by rw [h (V a u), hW a u, huv]
  have he := ch22_phase_global_of_transitive g σ hc ht
  let j0 : Ch4Grid d n := fun _ => 0
  refine ⟨g j0, hg j0, ?_⟩
  intro u j
  rw [h u]
  change g j * ch23Fourier d n u j = g j0 * ch23Fourier d n u j
  rw [he j j0]

/-! ## 23.6　二モードの具体例
Fin 2 の Hadamard は一方向 N=2 の正規化 DFT の具体式。
三方向 N=2 の格子は8モードであり、この2モード例とは区別する。
Fin 1→Fin 2 の添字同値を用いた一般核との同一性はここでは形式化しない。
-/

def ch23Hadamard (u : TemporalAmplitude (Fin 2)) : TemporalAmplitude (Fin 2) :=
  fun i => if i = 0 then (u 0 + u 1) / (Real.sqrt 2 : ℂ)
    else (u 0 - u 1) / (Real.sqrt 2 : ℂ)

theorem ch23_sqrt_two_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem ch23_hadamard_inverse (u : TemporalAmplitude (Fin 2)) :
    ch23Hadamard (ch23Hadamard u) = u := by
  let s : ℂ := Real.sqrt 2
  have hs : s*s = 2 := by simpa only [s, pow_two] using ch23_sqrt_two_sq
  have hn : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    norm_num at hs
  funext i
  fin_cases i
  · norm_num [ch23Hadamard]
    change ((u 0+u 1)/s + (u 0-u 1)/s)/s = u 0
    calc
      _ = (2*u 0)/(s*s) := by field_simp [hn] <;> ring
      _ = _ := by rw [hs]; ring
  · norm_num [ch23Hadamard]
    change ((u 0+u 1)/s - (u 0-u 1)/s)/s = u 1
    calc
      _ = (2*u 1)/(s*s) := by field_simp [hn] <;> ring
      _ = _ := by rw [hs]; ring

theorem ch23_hadamard_inner :
    Ch5InnerPreserving ch23Hadamard := by
  intro u v

  let s : ℂ := Real.sqrt 2

  have hs : s * s = 2 := by
    simpa only [s, pow_two] using ch23_sqrt_two_sq

  have hstar : star s = s := by
    simp [s]

  have hconj : (starRingEnd ℂ) s = s := by
    exact hstar

  have hn : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    norm_num at hs

  have h0 (w : TemporalAmplitude (Fin 2)) :
      ch23Hadamard w 0 = (w 0 + w 1) / s := by
    norm_num [ch23Hadamard, s]

  have h1 (w : TemporalAmplitude (Fin 2)) :
      ch23Hadamard w 1 = (w 0 - w 1) / s := by
    norm_num [ch23Hadamard, s]

  unfold temporalInner
  simp only [Fin.sum_univ_two]
  rw [h0 u, h0 v, h1 u, h1 v]

  change
    (starRingEnd ℂ) ((u 0 + u 1) / s) *
        ((v 0 + v 1) / s) +
      (starRingEnd ℂ) ((u 0 - u 1) / s) *
        ((v 0 - v 1) / s) =
      (starRingEnd ℂ) (u 0) * v 0 +
        (starRingEnd ℂ) (u 1) * v 1

  simp only [map_div₀, map_add, map_sub, hconj]

  calc
    _ = (2 * ((starRingEnd ℂ) (u 0) * v 0 +
        (starRingEnd ℂ) (u 1) * v 1)) / (s * s) := by
          field_simp [hn] <;> ring
    _ = _ := by
      rw [hs]
      ring

/-- 独立に固定された二値の符号作用・交換作用の対応。 -/
theorem ch23_hadamard_z (u : TemporalAmplitude (Fin 2)) :
    ch23Hadamard (ch9Z u) = ch9X (ch23Hadamard u) := by
  funext i
  fin_cases i <;> norm_num [ch23Hadamard, ch9Z, ch9X, sub_eq_add_neg] <;> ring

theorem ch23_hadamard_x (u : TemporalAmplitude (Fin 2)) :
    ch23Hadamard (ch9X u) = ch9Z (ch23Hadamard u) := by
  funext i
  fin_cases i <;> norm_num [ch23Hadamard, ch9Z, ch9X] <;> ring

/-- 交換された二つの準備は出力の位置確率では識別できない。
    第25章で第21章の q と 1-q の二群に適用する。 -/
theorem ch23_hadamard_swap_position {X : Type} (loc : Fin 2 → X)
    (u : TemporalAmplitude (Fin 2)) :
    Ch22PositionSame loc (ch23Hadamard (ch9X u)) (ch23Hadamard u) := by
  rw [ch23_hadamard_x]
  intro x
  unfold ch22PositionWeight
  rw [show bornWeight (ch9Z (ch23Hadamard u)) = bornWeight (ch23Hadamard u) from
    funext (ch9_z_mode_fixed (ch23Hadamard u))]

/-! ## 23.7　証明範囲と監査
単なる内積保存は物理的な位置や時計の同定ではない。
固定周期格子の比較作用のみを検査する。三次元連続空間、
独立に定めた変位写像 F、実位置測定の物理実装、質量殻上の
全準備可能性は別の条件である。第24章で制約・保存量を検査する。
以下は監査命令であり実行結果ではない。
-/

#print axioms ch23_character_move
#print axioms ch23_column_norm
#print axioms ch23_column_orthogonal
#print axioms ch23_gram
#print axioms ch23_adjoint_left
#print axioms ch23_adjoint_right
#print axioms ch23_inverse_fourier
#print axioms ch23_fourier_inverse
#print axioms ch23_fourier_inner
#print axioms ch23_fourier_normalized
#print axioms ch23_fourier_modulate
#print axioms ch23_fourier_shift
#print axioms ch23_fourier_weyl
#print axioms ch23_position_correspondence
#print axioms ch23_global_correspondence
#print axioms ch23_hadamard_inverse
#print axioms ch23_hadamard_inner
#print axioms ch23_hadamard_swap_position

end TemporalReconstruction
