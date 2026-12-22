module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.GroupTheory.FreeGroup.ConjugateBasis
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Explicit Free and Projectively Free Subgroups of Orthogonal and Unitary Matrix Groups

This module constructs explicit free subgroups of arbitrary finite rank inside $\mathrm{SO}(3)$,
$\mathrm{SU}(d)$, and $\mathrm{U}(d)$ for every dimension $d \ge 2$, together with projective
freeness modulo scalar matrices and sharpness witnesses at $d = 1$.

Following Wagon (*The Banach--Tarski Paradox*, Cambridge University Press) and
Magnus--Karrass--Solitar (*Combinatorial Group Theory*), rotations about the third and first axes
by $\arccos(1/3)$ generate a rank-$2$ free subgroup of $\mathrm{SO}(3)$ via scaled coordinates
modulo $3$. Conjugate embeddings $x_0^{r+1} x_1 x_0^{-(r+1)}$, proved injective via a permutation
action on $\mathrm{FreeGroup}(\mathrm{Fin}\, k) \times \mathbb{Z}$, together with the double cover
$\mathrm{SU}(2) \to \mathrm{SO}(3)$, Nielsen automorphisms, and block stabilization yield
projectively free families in $\mathrm{SU}(d)$ and $\mathrm{U}(d)$ for all $d \ge 2$ under
standard Lean axioms.

## Main declarations

- `Matrix.SpecialOrthogonalGroup.wagonRotZ`, `Matrix.SpecialOrthogonalGroup.wagonRotX`,
  `Matrix.SpecialOrthogonalGroup.wagonRot_lift_injective`,
  `Matrix.SpecialOrthogonalGroup.isFreeGroup_wagonRot_range`: rank-$2$ free rotations in
  $\mathrm{SO}(3)$.
- `FreeGroup.rankTwoEmbed`, `FreeGroup.rankTwoEmbed_injective`,
  `FreeGroup.exists_injective_lift_fin_two`, `FreeGroup.nielsenRightMul`,
  `FreeGroup.nielsenLeftMul`: conjugate embeddings and rank-$2$ Nielsen automorphisms.
- `Matrix.SpecialUnitaryGroup.embedLe`, `Matrix.SpecialUnitaryGroup.exists_lift_ne_smul_one`,
  `Matrix.SpecialUnitaryGroup.exists_injective_freeGroup_lift`,
  `Matrix.SpecialUnitaryGroup.exists_diagonal_lift_ne_smul_one`,
  `Matrix.SpecialUnitaryGroup.subsingleton_fin_one`,
  `Matrix.SpecialUnitaryGroup.not_injective_freeGroup_fin_one`: block stabilization, projective
  freeness in $\mathrm{SU}(d)$ for $d \ge 2$, diagonal witness in $\mathrm{SU}(2)$, and $d = 1$
  obstruction.
- `Matrix.UnitaryGroup.exists_lift_ne_smul_one`,
  `Matrix.UnitaryGroup.exists_injective_freeGroup_lift`,
  `Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one`,
  `Matrix.UnitaryGroup.exists_eq_smul_one_fin_one`,
  `Matrix.UnitaryGroup.not_injective_freeGroup_fin_two_fin_one`: projective freeness and diagonal
  phase witnesses in $\mathrm{U}(d)$ for $d \ge 2$, and $d = 1$ obstructions.

after Stan Wagon,
*The Banach--Tarski Paradox*, Cambridge University Press, and Wilhelm Magnus, Abraham Karrass, and
Donald Solitar, *Combinatorial Group Theory*:
- module scope.
- `Matrix.SpecialOrthogonalGroup.wagonRotZ`,
  `Matrix.SpecialOrthogonalGroup.coe_wagonRotZ`, `Matrix.SpecialOrthogonalGroup.wagonRotX`,
  `Matrix.SpecialOrthogonalGroup.coe_wagonRotX`.
-
  `Matrix.SpecialOrthogonalGroup.wagonRot_lift_injective`,
  `Matrix.SpecialOrthogonalGroup.isFreeGroup_wagonRot_range`.
- `FreeGroup.isFreeGroup_range_of_injective`,
  `FreeGroup.rankTwoEmbed`, `FreeGroup.rankTwoEmbed_def`, `FreeGroup.rankTwoEmbed_of`,
  `FreeGroup.rankTwoEmbed_injective`, `FreeGroup.exists_injective_lift_fin_two`,
  `FreeGroup.nielsenRightMul`, `FreeGroup.nielsenRightMul_of_zero`,
  `FreeGroup.nielsenRightMul_of_one`, `FreeGroup.lift_fin_two_mul_right`,
  `FreeGroup.nielsenLeftMul`, `FreeGroup.nielsenLeftMul_of_zero`,
  `FreeGroup.nielsenLeftMul_of_one`, `FreeGroup.lift_fin_two_mul_left`.
- `Matrix.SpecialUnitaryGroup.embedLe`,
  `Matrix.SpecialUnitaryGroup.embedLe_def`, `Matrix.SpecialUnitaryGroup.embedLe_apply_castLE`,
  `Matrix.SpecialUnitaryGroup.embedLe_injective`,
  `Matrix.SpecialUnitaryGroup.eq_smul_one_of_embedLe_eq_smul_one`,
  `Matrix.SpecialUnitaryGroup.injective_of_lift_ne_smul_one`,
  `Matrix.SpecialUnitaryGroup.exists_fin_two_lift_ne_smul_one`,
  `Matrix.SpecialUnitaryGroup.exists_lift_ne_smul_one`,
  `Matrix.SpecialUnitaryGroup.exists_injective_freeGroup_lift`,
  `Matrix.SpecialUnitaryGroup.exists_isFreeGroup_subgroup`,
  `Matrix.SpecialUnitaryGroup.exists_diagonal_lift_ne_smul_one`.
- `Matrix.UnitaryGroup.injective_of_lift_ne_smul_one`,
  `Matrix.UnitaryGroup.exists_lift_ne_smul_one`,
  `Matrix.UnitaryGroup.exists_injective_freeGroup_lift`,
  `Matrix.UnitaryGroup.exists_isFreeGroup_subgroup`,
  `Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one`.
- `Matrix.SpecialUnitaryGroup.eq_one_fin_one`,
  `Matrix.SpecialUnitaryGroup.subsingleton_fin_one`,
  `Matrix.SpecialUnitaryGroup.not_injective_freeGroup_fin_one`,
  `Matrix.UnitaryGroup.exists_eq_smul_one_fin_one`,
  `Matrix.UnitaryGroup.not_injective_freeGroup_fin_two_fin_one`.

## References

* Alessandro Foligno, Bruno Bertini, *Entanglement of Disjoint Intervals in Dual-Unitary
  Circuits: Exact Results*, arXiv:2408.16750 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Explicit Rank-2 Free Rotations in `SO(3)` -/

namespace Matrix.SpecialOrthogonalGroup

private theorem wagonRotZ_matrix_mem :
    Matrix.of ![![(1 : ℝ) / 3, -2 * Real.sqrt 2 / 3, 0],
      ![2 * Real.sqrt 2 / 3, 1 / 3, 0], ![0, 0, 1]] ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> nlinarith [hsq]
  · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (4 / 9 : ℝ) * hsq

private theorem wagonRotX_matrix_mem :
    Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1 / 3, -2 * Real.sqrt 2 / 3],
      ![0, 2 * Real.sqrt 2 / 3, 1 / 3]] ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> nlinarith [hsq]
  · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (4 / 9 : ℝ) * hsq

/-- Rotation in $\mathrm{SO}(3)$ about the third coordinate axis with $\cos \theta = 1/3$ and
$\sin \theta = 2\sqrt{2}/3$. -/
noncomputable def wagonRotZ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1 / 3, -2 * Real.sqrt 2 / 3, 0], ![2 * Real.sqrt 2 / 3, 1 / 3, 0], ![0, 0, 1]],
    wagonRotZ_matrix_mem⟩

@[simp]
theorem coe_wagonRotZ :
    (wagonRotZ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1 / 3, -2 * Real.sqrt 2 / 3, 0],
        ![2 * Real.sqrt 2 / 3, 1 / 3, 0], ![0, 0, 1]] := by rfl

/-- Rotation in $\mathrm{SO}(3)$ about the first coordinate axis with $\cos \theta = 1/3$ and
$\sin \theta = 2\sqrt{2}/3$. -/
noncomputable def wagonRotX : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 1 / 3, -2 * Real.sqrt 2 / 3], ![0, 2 * Real.sqrt 2 / 3, 1 / 3]],
    wagonRotX_matrix_mem⟩

@[simp]
theorem coe_wagonRotX :
    (wagonRotX : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, 1 / 3, -2 * Real.sqrt 2 / 3],
        ![0, 2 * Real.sqrt 2 / 3, 1 / 3]] := by rfl

private noncomputable def wagonVec (t : ℤ × ℤ × ℤ) : Fin 3 → ℝ :=
  ![(t.1 : ℝ) * Real.sqrt 2, (t.2.1 : ℝ), (t.2.2 : ℝ) * Real.sqrt 2]

private def wagonStep (s : Fin 2 × Bool) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if s.1.val = 0 then
    if s.2 then (t.1 - 2 * t.2.1, 4 * t.1 + t.2.1, 3 * t.2.2)
    else (t.1 + 2 * t.2.1, -4 * t.1 + t.2.1, 3 * t.2.2)
  else
    if s.2 then (3 * t.1, t.2.1 - 4 * t.2.2, 2 * t.2.1 + t.2.2)
    else (3 * t.1, t.2.1 + 4 * t.2.2, -2 * t.2.1 + t.2.2)

private noncomputable def wagonGen (s : Fin 2 × Bool) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  cond s.2 (![wagonRotZ, wagonRotX] s.1) (![wagonRotZ, wagonRotX] s.1)⁻¹

private theorem smul_wagonGen_mulVec (s : Fin 2 × Bool) (t : ℤ × ℤ × ℤ) :
    (3 : ℝ) • ((wagonGen s : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ wagonVec t) =
      wagonVec (wagonStep s t) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (t.1 : ℝ) * Real.sqrt 2 ^ 2 = 2 * t.1 := by rw [hsq]; ring
  have h3 : (t.2.2 : ℝ) * Real.sqrt 2 ^ 2 = 2 * t.2.2 := by rw [hsq]; ring
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b <;> ext k <;> fin_cases k <;>
    simp [wagonGen, wagonVec, wagonStep, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ← Matrix.star_eq_inv] <;> ring_nf <;> linarith [h1, h3]

private def wagonWordTriple : List (Fin 2 × Bool) → ℤ × ℤ × ℤ
  | [] => (0, 1, 0)
  | s :: tl => wagonStep s (wagonWordTriple tl)

private theorem pow_three_smul_prod_wagonGen (L : List (Fin 2 × Bool)) :
    (3 : ℝ) ^ L.length •
        ((((L.map wagonGen).prod : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0]) =
      wagonVec (wagonWordTriple L) := by
  induction L with
  | nil => ext k; fin_cases k <;> simp [wagonVec, wagonWordTriple]
  | cons s tl ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons, Submonoid.coe_mul,
      ← Matrix.mulVec_mulVec, mul_smul]
    rw [← Matrix.mulVec_smul, ih, smul_wagonGen_mulVec, wagonWordTriple]

private def wagonMod3Inv (s : Fin 2 × Bool) (t : ℤ × ℤ × ℤ) : Prop :=
  if s.1.val = 0 then
    if s.2 then (t.1 - t.2.1) % 3 = 0 ∧ t.2.2 % 3 = 0 ∧ t.2.1 % 3 ≠ 0
    else (t.1 + t.2.1) % 3 = 0 ∧ t.2.2 % 3 = 0 ∧ t.2.1 % 3 ≠ 0
  else
    if s.2 then t.1 % 3 = 0 ∧ (t.2.1 + t.2.2) % 3 = 0 ∧ t.2.1 % 3 ≠ 0
    else t.1 % 3 = 0 ∧ (t.2.1 - t.2.2) % 3 = 0 ∧ t.2.1 % 3 ≠ 0

private theorem reduce_cons_eq_self {α : Type*} [DecidableEq α] {s : α × Bool}
    {tl : List (α × Bool)} (h : FreeGroup.reduce (s :: tl) = s :: tl) :
    FreeGroup.reduce tl = tl ∧ ∀ s' tl', tl = s' :: tl' → ¬(s.1 = s'.1 ∧ s.2 = !s'.2) := by
  have hlen : (FreeGroup.reduce tl).length ≤ tl.length := FreeGroup.reduce.red.length_le
  rw [FreeGroup.reduce.cons] at h
  cases htl : FreeGroup.reduce tl with
  | nil =>
    rw [htl] at h; injection h with _ htl_eq; subst htl_eq
    exact ⟨htl, by intro _ _ h'; cases h'⟩
  | cons hd tl' =>
    rw [htl] at h hlen; dsimp only at h
    split_ifs at h with hif
    · have hbad := congrArg List.length h
      simp only [List.length_cons] at hbad hlen; omega
    · injection h with _ hrest; rw [← hrest]
      refine ⟨rfl, fun s' _ hcons => ?_⟩
      injection hcons with hs _; subst hs; exact hif

private theorem wagonMod3Inv_of_reduce_eq {s : Fin 2 × Bool} :
    ∀ {tl : List (Fin 2 × Bool)},
      FreeGroup.reduce (s :: tl) = s :: tl →
      wagonMod3Inv s (wagonWordTriple (s :: tl))
  | [], _ => by
    rcases s with ⟨⟨_ | _ | n, hn⟩, _ | _⟩ <;> try omega
    all_goals simp [wagonMod3Inv, wagonWordTriple, wagonStep]
  | s' :: tl', hred => by
    obtain ⟨htl, hne⟩ := reduce_cons_eq_self hred
    have ih := wagonMod3Inv_of_reduce_eq htl
    have hnb := hne s' tl' rfl
    change wagonMod3Inv s (wagonStep s (wagonWordTriple (s' :: tl')))
    generalize wagonWordTriple (s' :: tl') = t at ih ⊢
    rcases s with ⟨⟨_ | _ | n, hn⟩, _ | _⟩ <;> try omega
    all_goals rcases s' with ⟨⟨_ | _ | m, hm⟩, _ | _⟩ <;> try omega
    all_goals simp only [Fin.ext_iff, Bool.not_true, Bool.not_false, and_self,
      not_true_eq_false] at hnb
    all_goals simp only [wagonMod3Inv, wagonStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
       ↓reduceIte, Bool.false_eq_true] at ih ⊢
    all_goals omega

/-- The rotations `wagonRotZ` and `wagonRotX` generate a free subgroup of rank $2$ in
$\mathrm{SO}(3)$: the induced homomorphism from $\mathrm{FreeGroup}(\mathrm{Fin}\, 2)$ is
injective. -/
theorem wagonRot_lift_injective :
    Function.Injective (FreeGroup.lift ![wagonRotZ, wagonRotX]) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw => ?_
  by_contra hne
  have hword : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hne
  cases hw_eq : w.toWord with
  | nil => exact hword hw_eq
  | cons s tl =>
    have hinv := wagonMod3Inv_of_reduce_eq (by simpa [hw_eq] using FreeGroup.reduce_toWord w)
    have hb_mod : (wagonWordTriple (s :: tl)).2.1 % 3 ≠ 0 := by
      rcases s with ⟨⟨_ | _ | n, hn⟩, _ | _⟩ <;> try omega
      all_goals exact hinv.2.2
    have hprod : (List.map wagonGen (s :: tl)).prod = 1 := by
      have hmk := FreeGroup.mk_toWord (x := w)
      rw [hw_eq] at hmk; rwa [← hmk, FreeGroup.lift_mk] at hw
    have hvec := pow_three_smul_prod_wagonGen (s :: tl)
    rw [hprod] at hvec
    have hcoord := congr_fun hvec 1
    simp only [OneMemClass.coe_one, Matrix.one_mulVec, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, wagonVec, List.length_cons] at hcoord
    have heq : (3 ^ (tl.length + 1) : ℤ) = (wagonWordTriple (s :: tl)).2.1 := by
      exact_mod_cast hcoord
    exact hb_mod (by rw [← heq, pow_succ]; omega)

/-- The subgroup of $\mathrm{SO}(3)$ generated by `wagonRotZ` and `wagonRotX` is a free group. -/
theorem isFreeGroup_wagonRot_range :
    IsFreeGroup (FreeGroup.lift ![wagonRotZ, wagonRotX]).range :=
  ((FreeGroupBasis.ofFreeGroup (Fin 2)).map
    (MonoidHom.ofInjective wagonRot_lift_injective)).isFreeGroup

end Matrix.SpecialOrthogonalGroup

/-! ### Rank-`k` Embeddings and Nielsen Automorphisms on `FreeGroup (Fin 2)` -/

namespace FreeGroup

/-- The image of any injective homomorphism out of a free group is a free group. -/
theorem isFreeGroup_range_of_injective {ι G : Type*} [Group G] {f : FreeGroup ι →* G}
    (hf : Function.Injective f) : IsFreeGroup f.range :=
  ((FreeGroupBasis.ofFreeGroup ι).map (MonoidHom.ofInjective hf)).isFreeGroup

/-- Group homomorphism embedding `FreeGroup (Fin k)` into `FreeGroup (Fin 2)` by sending the
$r$-th generator to $x_0^{r+1} x_1 x_0^{-(r+1)}$. -/
def rankTwoEmbed (k : ℕ) : FreeGroup (Fin k) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun r : Fin k ↦
    (FreeGroup.of 0) ^ ((r : ℕ) + 1) * FreeGroup.of 1 * ((FreeGroup.of 0) ^ ((r : ℕ) + 1))⁻¹

theorem rankTwoEmbed_def (k : ℕ) :
    rankTwoEmbed k =
      FreeGroup.lift fun r : Fin k ↦
        (FreeGroup.of 0) ^ ((r : ℕ) + 1) * FreeGroup.of 1 *
          ((FreeGroup.of 0) ^ ((r : ℕ) + 1))⁻¹ := by rfl

@[simp]
theorem rankTwoEmbed_of {k : ℕ} (r : Fin k) :
    rankTwoEmbed k (FreeGroup.of r) =
      (FreeGroup.of 0) ^ ((r : ℕ) + 1) * FreeGroup.of 1 *
        ((FreeGroup.of 0) ^ ((r : ℕ) + 1))⁻¹ := by
  simp [rankTwoEmbed]

/-- The conjugate generator map `rankTwoEmbed k` injects `FreeGroup (Fin k)` into
`FreeGroup (Fin 2)` for every `k : ℕ`. -/
theorem rankTwoEmbed_injective (k : ℕ) : Function.Injective (rankTwoEmbed k) := by
  have h : rankTwoEmbed k = FreeGroup.lift fun r : Fin k ↦
      (FreeGroup.of (0 : Fin 2)) ^ (((r : ℕ) + 1 : ℕ) : ℤ) * FreeGroup.of (1 : Fin 2) *
        ((FreeGroup.of (0 : Fin 2)) ^ (((r : ℕ) + 1 : ℕ) : ℤ))⁻¹ := by
    ext r; simp only [rankTwoEmbed_of, FreeGroup.lift_apply_of, zpow_natCast]
  rw [h]
  exact (FreeGroup.injective_lift_conj_zpow_iff_of_ne (by decide : (1 : Fin 2) ≠ 0)).mpr
    fun _ _ hab ↦ Fin.ext (by omega)

/-- Every free group on a finite index type embeds into `FreeGroup (Fin 2)` via an explicit lifted
generator family. -/
theorem exists_injective_lift_fin_two (ι : Type*) [Finite ι] :
    ∃ g : ι → FreeGroup (Fin 2), Function.Injective (FreeGroup.lift g) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨fun i => rankTwoEmbed k (FreeGroup.of (e i)), ?_⟩
  have hcomp : FreeGroup.lift (fun i => rankTwoEmbed k (FreeGroup.of (e i))) =
      (rankTwoEmbed k).comp (FreeGroup.freeGroupCongr e).toMonoidHom := by ext i; simp
  rw [hcomp]
  exact (rankTwoEmbed_injective k).comp (FreeGroup.freeGroupCongr e).injective

/-- Elementary Nielsen automorphism of `FreeGroup (Fin 2)` sending `(x₀, x₁)` to
`(x₁, x₀ * x₁)`. -/
def nielsenRightMul : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1])
    (FreeGroup.lift ![FreeGroup.of 1 * (FreeGroup.of 0)⁻¹, FreeGroup.of 0])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

@[simp]
theorem nielsenRightMul_of_zero :
    nielsenRightMul (FreeGroup.of 0) = FreeGroup.of 1 := by simp [nielsenRightMul]

@[simp]
theorem nielsenRightMul_of_one :
    nielsenRightMul (FreeGroup.of 1) = FreeGroup.of 0 * FreeGroup.of 1 := by
  simp [nielsenRightMul]

/-- Factoring `FreeGroup.lift ![b, a * b]` through `nielsenRightMul`. -/
theorem lift_fin_two_mul_right {G : Type*} [Group G] (a b : G) :
    FreeGroup.lift ![b, a * b] = (FreeGroup.lift ![a, b]).comp nielsenRightMul.toMonoidHom := by
  ext i; fin_cases i <;> simp

/-- Elementary Nielsen automorphism of `FreeGroup (Fin 2)` sending `(x₀, x₁)` to
`(x₁, x₁ * x₀)`. -/
def nielsenLeftMul : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 1 * FreeGroup.of 0])
    (FreeGroup.lift ![(FreeGroup.of 0)⁻¹ * FreeGroup.of 1, FreeGroup.of 0])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

@[simp]
theorem nielsenLeftMul_of_zero :
    nielsenLeftMul (FreeGroup.of 0) = FreeGroup.of 1 := by simp [nielsenLeftMul]

@[simp]
theorem nielsenLeftMul_of_one :
    nielsenLeftMul (FreeGroup.of 1) = FreeGroup.of 1 * FreeGroup.of 0 := by simp [nielsenLeftMul]

/-- Factoring `FreeGroup.lift ![b, b * a]` through `nielsenLeftMul`. -/
theorem lift_fin_two_mul_left {G : Type*} [Group G] (a b : G) :
    FreeGroup.lift ![b, b * a] = (FreeGroup.lift ![a, b]).comp nielsenLeftMul.toMonoidHom := by
  ext i; fin_cases i <;> simp

end FreeGroup

/-! ### Projectively Free Subgroups of `SU(d)` for `2 ≤ d` and Dimension-1 Obstruction -/

namespace Matrix.SpecialUnitaryGroup

section BlockEmbed

variable {α : Type*} [CommRing α] [StarRing α]

/-- Upper-left block-diagonal stabilization `A ↦ diag(A, 1_{d - m})` from
`Matrix.specialUnitaryGroup (Fin m) α` into `Matrix.specialUnitaryGroup (Fin d) α` for `m ≤ d`. -/
def embedLe {m d : ℕ} (hm : m ≤ d) :
    Matrix.specialUnitaryGroup (Fin m) α →* Matrix.specialUnitaryGroup (Fin d) α where
  toFun A :=
    ⟨Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
        (Matrix.fromBlocks (A : Matrix (Fin m) (Fin m) α) 0 0 1),
      Matrix.mem_specialUnitaryGroup_iff.mpr
        ⟨(Matrix.reindex_fromBlocks_zero_zero_mem_unitary_iff _).mpr ⟨A.property.1, one_mem _⟩,
          by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
             exact A.property.2⟩⟩
  map_one' := Subtype.ext <| by
    dsimp only
    rw [OneMemClass.coe_one, Matrix.fromBlocks_one, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv, OneMemClass.coe_one]
  map_mul' A B := Subtype.ext <| by
    simp only [Matrix.reindex_apply, Submonoid.coe_mul, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]

theorem embedLe_def {m d : ℕ} (hm : m ≤ d) (A : Matrix.specialUnitaryGroup (Fin m) α) :
    (embedLe hm A : Matrix (Fin d) (Fin d) α) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
        (Matrix.fromBlocks (A : Matrix (Fin m) (Fin m) α) 0 0 1) := by
  simp [embedLe]

@[simp]
theorem embedLe_apply_castLE {m d : ℕ} (hm : m ≤ d) (A : Matrix.specialUnitaryGroup (Fin m) α)
    (i j : Fin m) :
    (embedLe hm A : Matrix (Fin d) (Fin d) α) (Fin.castLE hm i) (Fin.castLE hm j) =
      (A : Matrix (Fin m) (Fin m) α) i j := by
  have he : ∀ k : Fin m,
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))).symm (Fin.castLE hm k) =
        Sum.inl k := fun k =>
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))).injective (by ext; simp)
  rw [embedLe_def, Matrix.reindex_apply, Matrix.submatrix_apply, he, he,
    Matrix.fromBlocks_apply₁₁]

/-- Upper-left block stabilization `embedLe hm` is injective. -/
theorem embedLe_injective {m d : ℕ} (hm : m ≤ d) :
    Function.Injective (embedLe (α := α) hm) := fun A B hAB => by
  ext i j
  simpa using congr_fun₂ (congrArg Subtype.val hAB) (Fin.castLE hm i) (Fin.castLE hm j)

/-- If the block-stabilized matrix `embedLe hm A` is a scalar multiple `c • 1` of the identity,
then `A` itself equals `c • 1`. -/
theorem eq_smul_one_of_embedLe_eq_smul_one {m d : ℕ} (hm : m ≤ d)
    {A : Matrix.specialUnitaryGroup (Fin m) α} {c : α}
    (hc : (embedLe hm A : Matrix (Fin d) (Fin d) α) = c • 1) :
    (A : Matrix (Fin m) (Fin m) α) = c • 1 := by
  ext i j
  simpa [Matrix.one_apply, Fin.castLE_inj] using
    congr_fun₂ hc (Fin.castLE hm i) (Fin.castLE hm j)

end BlockEmbed

/-- Any generator family in `Matrix.specialUnitaryGroup n R` whose nontrivial free words never
evaluate to scalar matrices defines an injective homomorphism from `FreeGroup ι`. -/
theorem injective_of_lift_ne_smul_one {ι n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [StarRing R] {g : ι → Matrix.specialUnitaryGroup n R}
    (hg : ∀ w : FreeGroup ι, w ≠ 1 →
      ¬∃ c : R, ((FreeGroup.lift g w : Matrix.specialUnitaryGroup n R) : Matrix n n R) = c • 1) :
    Function.Injective (FreeGroup.lift g) :=
  (injective_iff_map_eq_one _).mpr fun w hw => by
    by_contra hne; exact hg w hne ⟨1, by simp [hw]⟩

private noncomputable def wagonZCircle : Circle :=
  ⟨((Real.sqrt 2 * Real.sqrt 3 / 3 : ℝ) : ℂ) - ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsum : (((Real.sqrt 2 * Real.sqrt 3 / 3 : ℝ) : ℂ) -
        ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I).re ^ 2 +
        (((Real.sqrt 2 * Real.sqrt 3 / 3 : ℝ) : ℂ) -
        ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I).im ^ 2 = 1 := by
      simp
      ring_nf
      rw [h2, h3]
      norm_num
    rw [hsum, Real.sqrt_one]⟩

private theorem toSO3_torusHom_wagonZCircle :
    TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom wagonZCircle) =
      Matrix.SpecialOrthogonalGroup.wagonRotZ := by
  ext i j
  rw [TauCeti.SU2.coe_toSO3_torusHom, Matrix.SpecialOrthogonalGroup.coe_wagonRotZ]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : ((wagonZCircle : ℂ) ^ 2).re = 1 / 3 := by
    simp [wagonZCircle, sq]
    ring_nf; rw [h2, h3]; norm_num
  have him : ((wagonZCircle : ℂ) ^ 2).im = -(2 * Real.sqrt 2 / 3) := by
    simp [wagonZCircle, sq]
    ring_nf; rw [h3]; ring
  fin_cases i <;> fin_cases j <;> simp [hre, him]; ring

private theorem su2_lift_ne_smul_one_of_toSO3 {d v : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hd : TauCeti.SU2.toSO3 d = Matrix.SpecialOrthogonalGroup.wagonRotZ)
    (hv : TauCeti.SU2.toSO3 v = Matrix.SpecialOrthogonalGroup.wagonRotX) :
    ∀ w : FreeGroup (Fin 2), w ≠ 1 →
      ¬∃ c : ℂ,
        ((FreeGroup.lift ![d, v] w : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
  intro w hw ⟨c, hc⟩
  have hcomp : TauCeti.SU2.toSO3.comp (FreeGroup.lift ![d, v]) =
      FreeGroup.lift ![Matrix.SpecialOrthogonalGroup.wagonRotZ,
        Matrix.SpecialOrthogonalGroup.wagonRotX] := by ext i; fin_cases i <;> simp [hd, hv]
  have hrot : TauCeti.SU2.toSO3 (FreeGroup.lift ![d, v] w) = 1 := by
    ext i j
    have hpauli : TauCeti.pauliRotation
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
          (FreeGroup.lift ![d, v] w)) = 1 :=
      (TauCeti.pauliRotation_eq_one_iff _).mpr ⟨c, hc⟩
    simpa [TauCeti.SU2.coe_toSO3] using congr_fun₂ hpauli i j
  exact hw (Matrix.SpecialOrthogonalGroup.wagonRot_lift_injective
    (by rw [← hcomp, MonoidHom.comp_apply, hrot, map_one]))

/-- In dimension $2$, there exist a real angle $\theta$ and elements $d, v \in \mathrm{SU}(2)$
with $d = \mathrm{diag}(e^{i\theta}, e^{-i\theta})$ such that none of the pairs $(d, v)$,
$(v, d v)$, or $(v, v d)$ sends any nontrivial word of $\mathrm{FreeGroup}(\mathrm{Fin}\, 2)$
to a scalar matrix. -/
theorem exists_diagonal_lift_ne_smul_one :
    ∃ (θ : ℝ) (d v : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (d : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] ∧
      (∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ, ((FreeGroup.lift ![d, v] w : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1) ∧
      (∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ, ((FreeGroup.lift ![v, d * v] w : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1) ∧
      (∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ, ((FreeGroup.lift ![v, v * d] w : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective wagonZCircle
  obtain ⟨v, hv⟩ := TauCeti.SU2.toSO3_surjective Matrix.SpecialOrthogonalGroup.wagonRotX
  let d : Matrix.specialUnitaryGroup (Fin 2) ℂ := TauCeti.SU2.torusExp θ
  have hd : TauCeti.SU2.toSO3 d = Matrix.SpecialOrthogonalGroup.wagonRotZ := by
    dsimp only [d]; rw [TauCeti.SU2.torusExp_def, hθ, toSO3_torusHom_wagonZCircle]
  have hbase := su2_lift_ne_smul_one_of_toSO3 hd hv
  refine ⟨θ, d, v, TauCeti.SU2.coe_torusExp θ, hbase, ?_, ?_⟩
  · intro w hw
    rw [FreeGroup.lift_fin_two_mul_right, MonoidHom.comp_apply]
    exact hbase _ (mt (map_eq_one_iff _ FreeGroup.nielsenRightMul.injective).mp hw)
  · intro w hw
    rw [FreeGroup.lift_fin_two_mul_left, MonoidHom.comp_apply]
    exact hbase _ (mt (map_eq_one_iff _ FreeGroup.nielsenLeftMul.injective).mp hw)

/-- For every dimension $d \ge 2$, there exists a pair of matrices in $\mathrm{SU}(d)$ whose
nontrivial free-group words never evaluate to scalar multiples of the identity. -/
theorem exists_fin_two_lift_ne_smul_one {d : ℕ} (hd : 2 ≤ d) :
    ∃ g : Fin 2 → Matrix.specialUnitaryGroup (Fin d) ℂ,
      ∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift g w : Matrix.specialUnitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  obtain ⟨_, g₀, g₁, _, hbase, _, _⟩ := exists_diagonal_lift_ne_smul_one
  refine ⟨fun i => embedLe hd (![g₀, g₁] i), fun w hw ⟨c, hc⟩ => ?_⟩
  have hhom : FreeGroup.lift (fun i => embedLe hd (![g₀, g₁] i)) =
      (embedLe hd).comp (FreeGroup.lift ![g₀, g₁]) := by ext i; simp
  rw [hhom, MonoidHom.comp_apply] at hc
  exact hbase w hw ⟨c, eq_smul_one_of_embedLe_eq_smul_one hd hc⟩

/-- For every dimension $d \ge 2$ and every finite index type $\iota$, there exists a family
$g : \iota \to \mathrm{SU}(d)$ such that no nontrivial word in $\mathrm{FreeGroup}(\iota)$ maps to
a scalar matrix $c \cdot I_d$. -/
theorem exists_lift_ne_smul_one {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Finite ι] :
    ∃ g : ι → Matrix.specialUnitaryGroup (Fin d) ℂ,
      ∀ w : FreeGroup ι, w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift g w : Matrix.specialUnitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  obtain ⟨u, hu⟩ := exists_fin_two_lift_ne_smul_one hd
  obtain ⟨e, he⟩ := FreeGroup.exists_injective_lift_fin_two ι
  refine ⟨fun i => FreeGroup.lift u (e i), fun w hw => ?_⟩
  have hcomp : FreeGroup.lift (fun i => FreeGroup.lift u (e i)) =
      (FreeGroup.lift u).comp (FreeGroup.lift e) := by ext i; simp
  rw [hcomp, MonoidHom.comp_apply]
  exact hu (FreeGroup.lift e w) (mt ((injective_iff_map_eq_one _).mp he _) hw)

/-- For every dimension $d \ge 2$ and every finite index type $\iota$, the free group on $\iota$
embeds into $\mathrm{SU}(d)$ via a lifted generator family. -/
theorem exists_injective_freeGroup_lift {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Finite ι] :
    ∃ g : ι → Matrix.specialUnitaryGroup (Fin d) ℂ, Function.Injective (FreeGroup.lift g) := by
  obtain ⟨g, hg⟩ := exists_lift_ne_smul_one hd ι
  exact ⟨g, injective_of_lift_ne_smul_one hg⟩

/-- Every $\mathrm{SU}(d)$ with $d \ge 2$ contains a free subgroup with a free basis indexed by
any given finite type $\iota$. -/
theorem exists_isFreeGroup_subgroup {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Finite ι] :
    ∃ H : Subgroup (Matrix.specialUnitaryGroup (Fin d) ℂ),
      Nonempty (FreeGroupBasis ι H) ∧ IsFreeGroup H := by
  obtain ⟨g, hg⟩ := exists_injective_freeGroup_lift hd ι
  let b := (FreeGroupBasis.ofFreeGroup ι).map (MonoidHom.ofInjective hg)
  exact ⟨(FreeGroup.lift g).range, ⟨b⟩, b.isFreeGroup⟩

/-- Every $1 \times 1$ special unitary matrix is equal to the identity. -/
theorem eq_one_fin_one {R : Type*} [CommRing R] [StarRing R]
    (A : Matrix.specialUnitaryGroup (Fin 1) R) : A = 1 := by
  have hdet : (A : Matrix (Fin 1) (Fin 1) R) 0 0 = 1 := by
    simpa [Matrix.det_fin_one] using A.property.2
  ext i j; fin_cases i; fin_cases j; exact hdet

/-- The group `Matrix.specialUnitaryGroup (Fin 1) R` is trivial (`Subsingleton`), showing that the
dimension bound $2 \le d$ for embedding nontrivial free groups into $\mathrm{SU}(d)$ is sharp. -/
theorem subsingleton_fin_one (R : Type*) [CommRing R] [StarRing R] :
    Subsingleton (Matrix.specialUnitaryGroup (Fin 1) R) :=
  ⟨fun A B => (eq_one_fin_one A).trans (eq_one_fin_one B).symm⟩

/-- For any nonempty generator alphabet $\iota$, no homomorphism from `FreeGroup ι` into
`Matrix.specialUnitaryGroup (Fin 1) R` is injective. -/
theorem not_injective_freeGroup_fin_one {ι R : Type*} [Nonempty ι] [CommRing R] [StarRing R]
    (f : FreeGroup ι →* Matrix.specialUnitaryGroup (Fin 1) R) :
    ¬Function.Injective f := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact fun hf =>
    FreeGroup.of_ne_one i₀ (hf ((eq_one_fin_one (f (FreeGroup.of i₀))).trans f.map_one.symm))

end Matrix.SpecialUnitaryGroup

/-! ### Projectively Free Subgroups of `U(d)` for `2 ≤ d` and Dimension-1 Obstructions -/

namespace Matrix.UnitaryGroup

/-- Any generator family in `Matrix.unitaryGroup n R` whose nontrivial free words never evaluate
to scalar matrices defines an injective homomorphism from `FreeGroup ι`. -/
theorem injective_of_lift_ne_smul_one {ι n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [StarRing R] {g : ι → Matrix.unitaryGroup n R}
    (hg : ∀ w : FreeGroup ι, w ≠ 1 →
      ¬∃ c : R, ((FreeGroup.lift g w : Matrix.unitaryGroup n R) : Matrix n n R) = c • 1) :
    Function.Injective (FreeGroup.lift g) :=
  (injective_iff_map_eq_one _).mpr fun w hw => by
    by_contra hne; exact hg w hne ⟨1, by simp [hw]⟩

/-- For every dimension $d \ge 2$ and every finite index type $\iota$, there exists a family
$g : \iota \to \mathrm{U}(d)$ such that no nontrivial word in $\mathrm{FreeGroup}(\iota)$ maps to
a scalar matrix $c \cdot I_d$. -/
theorem exists_lift_ne_smul_one {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Finite ι] :
    ∃ g : ι → Matrix.unitaryGroup (Fin d) ℂ,
      ∀ w : FreeGroup ι, w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift g w : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  obtain ⟨g, hg⟩ := Matrix.SpecialUnitaryGroup.exists_lift_ne_smul_one hd ι
  let ιHom :=
    Submonoid.inclusion (Matrix.specialUnitaryGroup_le_unitaryGroup (n := Fin d) (α := ℂ))
  refine ⟨fun i => ιHom (g i), fun w hw => ?_⟩
  have hcomp : FreeGroup.lift (fun i => ιHom (g i)) = ιHom.comp (FreeGroup.lift g) := by
    ext i; simp
  rw [hcomp, MonoidHom.comp_apply]
  exact hg w hw

/-- For every dimension $d \ge 2$ and every finite index type $\iota$, the free group on $\iota$
embeds into $\mathrm{U}(d)$ via a lifted generator family. -/
theorem exists_injective_freeGroup_lift {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Finite ι] :
    ∃ g : ι → Matrix.unitaryGroup (Fin d) ℂ, Function.Injective (FreeGroup.lift g) := by
  obtain ⟨g, hg⟩ := exists_lift_ne_smul_one hd ι
  exact ⟨g, injective_of_lift_ne_smul_one hg⟩

/-- Every $\mathrm{U}(d)$ with $d \ge 2$ contains a free subgroup with a free basis indexed by any
given finite type $\iota$. -/
theorem exists_isFreeGroup_subgroup {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Finite ι] :
    ∃ H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ),
      Nonempty (FreeGroupBasis ι H) ∧ IsFreeGroup H := by
  obtain ⟨g, hg⟩ := exists_injective_freeGroup_lift hd ι
  let b := (FreeGroupBasis.ofFreeGroup ι).map (MonoidHom.ofInjective hg)
  exact ⟨(FreeGroup.lift g).range, ⟨b⟩, b.isFreeGroup⟩

private theorem diag_exp_one_mem_unitaryGroup (φ : ℝ) :
    Matrix.diagonal ![Complex.exp (φ * Complex.I), 1] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

/-- In $\mathrm{U}(2)$, there exist a real phase $\varphi$ and unitaries $d, v \in \mathrm{U}(2)$
with $d = \mathrm{diag}(e^{i\varphi}, 1)$ such that none of the pairs $(d, v)$, $(v, d v)$, or
$(v, v d)$ sends any nontrivial reduced word of $\mathrm{FreeGroup}(\mathrm{Fin}\, 2)$ to a scalar
matrix. -/
theorem exists_diagonal_exp_lift_ne_smul_one :
    ∃ (φ : ℝ) (d v : Matrix.unitaryGroup (Fin 2) ℂ),
      (d : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![Complex.exp (φ * Complex.I), 1] ∧
      (∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ, ((FreeGroup.lift ![d, v] w : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1) ∧
      (∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ, ((FreeGroup.lift ![v, d * v] w : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1) ∧
      (∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ, ((FreeGroup.lift ![v, v * d] w : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = c • 1) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective Matrix.SpecialUnitaryGroup.wagonZCircle
  obtain ⟨v₀, hv₀⟩ := TauCeti.SU2.toSO3_surjective Matrix.SpecialOrthogonalGroup.wagonRotX
  let φ : ℝ := 2 * θ
  let d : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.diagonal ![Complex.exp (φ * Complex.I), 1], diag_exp_one_mem_unitaryGroup φ⟩
  let v : Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup v₀
  have hscalar_mem : Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj, ← Complex.exp_add]
  let zu : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Complex.exp (θ * Complex.I) • 1, hscalar_mem⟩
  have hd_eq : d = zu * Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
      (TauCeti.SU2.torusExp θ) := by
    apply Subtype.ext
    change Matrix.diagonal ![Complex.exp (φ * Complex.I), 1] =
      (Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (TauCeti.SU2.torusExp θ : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [φ, TauCeti.SU2.coe_torusExp, ← Complex.exp_add]; ring_nf
  have hzu_rot : TauCeti.pauliRotationHom zu = 1 := by
    ext i j
    have h1 : TauCeti.pauliRotation zu = 1 :=
      (TauCeti.pauliRotation_eq_one_iff zu).mpr ⟨Complex.exp (θ * Complex.I), rfl⟩
    simpa [TauCeti.coe_pauliRotationHom] using congr_fun₂ h1 i j
  have hd_rot : TauCeti.pauliRotationHom d = Matrix.SpecialOrthogonalGroup.wagonRotZ := by
    rw [hd_eq, map_mul, hzu_rot, one_mul]
    ext i j
    have hrot_z := congr_fun₂ (congrArg Subtype.val
      Matrix.SpecialUnitaryGroup.toSO3_torusHom_wagonZCircle) i j
    simpa [TauCeti.coe_pauliRotationHom, TauCeti.SU2.coe_toSO3, TauCeti.SU2.torusExp_def, hθ]
      using hrot_z
  have hv_rot : TauCeti.pauliRotationHom v = Matrix.SpecialOrthogonalGroup.wagonRotX := by
    ext i j
    simpa [TauCeti.coe_pauliRotationHom, TauCeti.SU2.coe_toSO3, v] using
      congr_fun₂ (congrArg Subtype.val hv₀) i j
  have hbase : ∀ w : FreeGroup (Fin 2), w ≠ 1 →
      ¬∃ c : ℂ, ((FreeGroup.lift ![d, v] w : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
    intro w hw ⟨c, hc⟩
    have hcomp : TauCeti.pauliRotationHom.comp (FreeGroup.lift ![d, v]) =
        FreeGroup.lift ![Matrix.SpecialOrthogonalGroup.wagonRotZ,
          Matrix.SpecialOrthogonalGroup.wagonRotX] := by
      ext i; fin_cases i <;> simp [hd_rot, hv_rot]
    have hrot : TauCeti.pauliRotationHom (FreeGroup.lift ![d, v] w) = 1 := by
      ext i j
      have h1 : TauCeti.pauliRotation (FreeGroup.lift ![d, v] w) = 1 :=
        (TauCeti.pauliRotation_eq_one_iff _).mpr ⟨c, hc⟩
      simpa [TauCeti.coe_pauliRotationHom] using congr_fun₂ h1 i j
    exact hw (Matrix.SpecialOrthogonalGroup.wagonRot_lift_injective
      (by rw [← hcomp, MonoidHom.comp_apply, hrot, map_one]))
  refine ⟨φ, d, v, rfl, hbase, ?_, ?_⟩
  · intro w hw
    rw [FreeGroup.lift_fin_two_mul_right, MonoidHom.comp_apply]
    exact hbase _ (mt (map_eq_one_iff _ FreeGroup.nielsenRightMul.injective).mp hw)
  · intro w hw
    rw [FreeGroup.lift_fin_two_mul_left, MonoidHom.comp_apply]
    exact hbase _ (mt (map_eq_one_iff _ FreeGroup.nielsenLeftMul.injective).mp hw)

/-- Every $1 \times 1$ unitary matrix is a scalar multiple of the identity, so projective freeness
cannot hold in dimension $1$. -/
theorem exists_eq_smul_one_fin_one {R : Type*} [CommRing R] [StarRing R]
    (U : Matrix.unitaryGroup (Fin 1) R) :
    ∃ c : R, (U : Matrix (Fin 1) (Fin 1) R) = c • 1 :=
  ⟨(U : Matrix (Fin 1) (Fin 1) R) 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩

/-- Because $1 \times 1$ matrices over a commutative ring commute, no homomorphism from
`FreeGroup (Fin 2)` into `Matrix.unitaryGroup (Fin 1) R` is injective. -/
theorem not_injective_freeGroup_fin_two_fin_one {R : Type*} [CommRing R] [StarRing R]
    (f : FreeGroup (Fin 2) →* Matrix.unitaryGroup (Fin 1) R) :
    ¬Function.Injective f := fun hf => by
  have hcomm_f : Commute (f (FreeGroup.of 0)) (f (FreeGroup.of 1)) := by
    rw [commute_iff_eq]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  have hcomm : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) :=
    (commute_iff_eq _ _).mpr (hf (by simpa [map_mul] using hcomm_f.eq))
  exact Fin.zero_ne_one (FreeGroup.eq_of_commute_of_of hcomm)

end Matrix.UnitaryGroup
