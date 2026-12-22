module

public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import PaperLib.GroupTheory.FiniteSimpleGroup.ClassicalTwoTransitive
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive
import PaperLib.GroupTheory.Perm.NormalMultipleTransitivity
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Prime

/-!
# Six-Transitive Finite Permutation Groups

This module formalizes the CFSG-backed classification of finite $6$-transitive permutation groups
as a `@[megatheorem_corollary]` of the Cameron–Praeger $2$-transitive classification
(`PaperLib.MulAction.cameronPraeger_doublyTransitive`) and the CFSG order table
(`TauCeti.CFSGIndex.natCard_group_eq_expectedOrder`), together with unmarked (under standard Lean
axioms) low-degree base cases and hypothesis-sharpness witnesses:

1. **Low-degree base cases and sharpness witnesses (under standard Lean axioms)**:
   unconditional proof for $6 \le |\Omega| \le 8$, the concrete degree-$8$ base case
   $\mathrm{Alt}(\mathrm{Fin}\ 8)$, the vacuous degree-$5$ sharpness counterexample showing
   $6 \le |\Omega|$ is sharp, and the affine group $\mathrm{AGL}_3(2)$ acting $3$-transitively on
   $\mathbb{F}_2^3$ without containing $\mathrm{Alt}(\mathbb{F}_2^3)$.
2. **CFSG-backed classification (`@[megatheorem_corollary]`)**:
   `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six` proves that every
   $6$-transitive subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ of cardinality at
   least $6$ contains $\mathrm{Alt}(\Omega)$. Corollaries give the `Nat.card` formulation, the
   dichotomy $G = \mathrm{Alt}(\Omega) \lor G = \top$, and the general action version for the image
   of `MulAction.toPermHom`.

## Main declarations

- `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six_of_card_le_eight`,
  `Equiv.Perm.isMultiplyPretransitive_six_alternatingGroup_fin_eight`,
  `Equiv.Perm.sharpness_vacuous_six_pretransitive_fin_five`, `Equiv.Perm.aglThreeTwo`,
  `Equiv.Perm.aglThreeTwo_def`, `Equiv.Perm.mem_aglThreeTwo_iff`,
  `Equiv.Perm.sharpness_three_pretransitive_agl_three_two`.
- `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six`,
  `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six_of_natCard`,
  `Equiv.Perm.eq_alternatingGroup_or_top_of_isMultiplyPretransitive_six`,
  `MulAction.alternatingGroup_le_range_toPermHom_of_isMultiplyPretransitive_six`.

## References

* Junyao Pan, *A note on the horizontal class transposition group*, arXiv:2604.12553 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section StandardAxiomsWitnesses

/-- Unconditional low-degree cases ($6 \le |\Omega| \le 8$) proved under standard Lean axioms:
every $6$-transitive subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ with
$6 \le |\Omega| \le 8$ contains $\mathrm{Alt}(\Omega)$. For $|\Omega| \in \{6, 7\}$,
$6$-transitivity implies $(|\Omega| - 1)$-transitivity and hence $G = \mathrm{Sym}(\Omega)$; for
$|\Omega| = 8$, $6 = |\Omega| - 2$ yields $\mathrm{Alt}(\Omega) \le G$ directly. -/
theorem Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six_of_card_le_eight
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ6 : 6 ≤ Fintype.card Ω) (hΩ8 : Fintype.card Ω ≤ 8)
    {G : Subgroup (Equiv.Perm Ω)} (h6 : MulAction.IsMultiplyPretransitive G Ω 6) :
    alternatingGroup Ω ≤ G := by
  have hcard : Fintype.card Ω = 6 ∨ Fintype.card Ω = 7 ∨ Fintype.card Ω = 8 := by omega
  rcases hcard with h6c | h7c | h8c
  · have h5 : MulAction.IsMultiplyPretransitive G Ω (Nat.card Ω - 1) :=
      @MulAction.isMultiplyPretransitive_of_le G Ω _ _ _ 6 h6
        (by rw [Nat.card_eq_fintype_card]; omega)
        (by rw [Nat.card_eq_fintype_card]; omega) _
    rw [Equiv.Perm.eq_top_of_isMultiplyPretransitive h5]
    exact le_top
  · have h6' : MulAction.IsMultiplyPretransitive G Ω (Nat.card Ω - 1) := by
      rwa [Nat.card_eq_fintype_card, h7c]
    rw [Equiv.Perm.eq_top_of_isMultiplyPretransitive h6']
    exact le_top
  · have h6' : MulAction.IsMultiplyPretransitive G Ω (Nat.card Ω - 2) := by
      rwa [Nat.card_eq_fintype_card, h8c]
    exact IsMultiplyPretransitive.alternatingGroup_le Ω G h6'

/-- Concrete base case (under standard Lean axioms): $A_8 = \mathrm{Alt}(\mathrm{Fin}\ 8)$ acts
$6$-transitively on `Fin 8` and satisfies $A_8 \le A_8$. -/
theorem Equiv.Perm.isMultiplyPretransitive_six_alternatingGroup_fin_eight :
    MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 8)) (Fin 8) 6 ∧
      alternatingGroup (Fin 8) ≤ alternatingGroup (Fin 8) :=
  ⟨by simpa only [Nat.card_fin] using alternatingGroup.isMultiplyPretransitive (Fin 8), le_rfl⟩

/-- Hypothesis-sharpness counterexample (under standard Lean axioms) for the cardinality bound
$6 \le |\Omega|$: on `Fin 5`, the trivial subgroup `⊥` is vacuously $6$-pretransitive (since
`Fin 6 ↪ Fin 5` is empty) while `¬ alternatingGroup (Fin 5) ≤ ⊥`. -/
theorem Equiv.Perm.sharpness_vacuous_six_pretransitive_fin_five :
    MulAction.IsMultiplyPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) 6 ∧
      ¬ alternatingGroup (Fin 5) ≤ (⊥ : Subgroup (Equiv.Perm (Fin 5))) := by
  refine ⟨?_, ?_⟩
  · rw [MulAction.isMultiplyPretransitive_iff]
    intro x _
    have hle : 6 ≤ 5 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x x.injective
    exact False.elim (by omega)
  · intro hle
    obtain ⟨⟨g, hg⟩, hne⟩ := exists_ne (1 : alternatingGroup (Fin 5))
    exact hne (Subtype.ext (Subgroup.mem_bot.mp (hle hg)))

/-- The affine general linear group $\mathrm{AGL}_3(2)$, realized as the subgroup of permutations of
$\mathbb{F}_2^3$ (`Fin 3 → ZMod 2`) preserving affine midpoints, i.e., satisfying
$\sigma(u + v + w) = \sigma(u) + \sigma(v) + \sigma(w)$ for all $u, v, w \in \mathbb{F}_2^3$. -/
def Equiv.Perm.aglThreeTwo : Subgroup (Equiv.Perm (Fin 3 → ZMod 2)) where
  carrier := {σ : Equiv.Perm (Fin 3 → ZMod 2) |
    ∀ u v w : Fin 3 → ZMod 2, σ (u + v + w) = σ u + σ v + σ w}
  mul_mem' := fun {σ τ} hσ hτ u v w ↦ by simp only [Equiv.Perm.mul_apply, hτ u v w, hσ _ _ _]
  one_mem' := fun _ _ _ ↦ rfl
  inv_mem' := fun {σ} hσ u v w ↦ by
    apply σ.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Definitional characterization of the underlying set of `Equiv.Perm.aglThreeTwo`. -/
theorem Equiv.Perm.aglThreeTwo_def :
    (Equiv.Perm.aglThreeTwo : Set (Equiv.Perm (Fin 3 → ZMod 2))) =
      {σ : Equiv.Perm (Fin 3 → ZMod 2) |
        ∀ u v w : Fin 3 → ZMod 2, σ (u + v + w) = σ u + σ v + σ w} := rfl

/-- Membership criterion for `Equiv.Perm.aglThreeTwo`. -/
@[simp, grind =]
theorem Equiv.Perm.mem_aglThreeTwo_iff {σ : Equiv.Perm (Fin 3 → ZMod 2)} :
    σ ∈ Equiv.Perm.aglThreeTwo ↔
      ∀ u v w : Fin 3 → ZMod 2, σ (u + v + w) = σ u + σ v + σ w :=
  Iff.rfl

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma vec_add_self (v : Fin 3 → ZMod 2) : v + v = 0 :=
  funext fun i ↦ zmod2_add_self (v i)

private lemma exists_add_perm_e0 (d : Fin 3 → ZMod 2) (hd : d ≠ 0) :
    ∃ L : Equiv.Perm (Fin 3 → ZMod 2),
      (∀ u v : Fin 3 → ZMod 2, L (u + v) = L u + L v) ∧ L d = ![1, 0, 0] := by
  have hex : ∃ i : Fin 3, d i = 1 := by
    by_contra h
    push Not at h
    apply hd
    ext i
    rcases zmod2_eq_zero_or_one (d i) with h0 | h1
    · exact h0
    · exact False.elim (h i h1)
  obtain ⟨i₀, hi₀⟩ := hex
  let P : Equiv.Perm (Fin 3 → ZMod 2) :=
    { toFun := fun v j ↦ v (Equiv.swap 0 i₀ j)
      invFun := fun v j ↦ v (Equiv.swap 0 i₀ j)
      left_inv := fun v ↦ by ext j; simp
      right_inv := fun v ↦ by ext j; simp }
  have hP_add : ∀ u v : Fin 3 → ZMod 2, P (u + v) = P u + P v := fun _ _ ↦ by ext j; rfl
  set d₁ := P d
  have hd₁0 : d₁ 0 = 1 := by simp [d₁, P, hi₀]
  let fT (v : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := fun j ↦
    match j.val with
    | 0 => v 0
    | 1 => v 1 + d₁ 1 * v 0
    | _ => v 2 + d₁ 2 * v 0
  let T : Equiv.Perm (Fin 3 → ZMod 2) :=
    { toFun := fT
      invFun := fT
      left_inv := fun v ↦ by
        ext j; fin_cases j <;> simp [fT, add_assoc, zmod2_add_self]
      right_inv := fun v ↦ by
        ext j; fin_cases j <;> simp [fT, add_assoc, zmod2_add_self] }
  have hT_add : ∀ u v : Fin 3 → ZMod 2, T (u + v) = T u + T v := fun u v ↦ by
    ext ⟨n, hj⟩
    change fT (u + v) ⟨n, hj⟩ = fT u ⟨n, hj⟩ + fT v ⟨n, hj⟩
    match n, hj with
    | 0, _ => rfl
    | 1, _ =>
      change (u 1 + v 1) + d₁ 1 * (u 0 + v 0) = (u 1 + d₁ 1 * u 0) + (v 1 + d₁ 1 * v 0)
      rw [mul_add]; abel
    | 2, _ =>
      change (u 2 + v 2) + d₁ 2 * (u 0 + v 0) = (u 2 + d₁ 2 * u 0) + (v 2 + d₁ 2 * v 0)
      rw [mul_add]; abel
    | _ + 3, hj => omega
  refine ⟨T * P, fun u v ↦ by simp [Equiv.Perm.mul_apply, hP_add, hT_add], ?_⟩
  change fT d₁ = ![1, 0, 0]
  ext j; fin_cases j <;> simp [fT, hd₁0, zmod2_add_self]

private lemma exists_add_perm_e0_e1 (d₁ d₂ : Fin 3 → ZMod 2)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₁₂ : d₁ ≠ d₂) :
    ∃ L : Equiv.Perm (Fin 3 → ZMod 2),
      (∀ u v : Fin 3 → ZMod 2, L (u + v) = L u + L v) ∧
        L d₁ = ![1, 0, 0] ∧ L d₂ = ![0, 1, 0] := by
  obtain ⟨L₁, hL₁_add, hL₁d₁⟩ := exists_add_perm_e0 d₁ hd₁
  have hL₁0 : L₁ 0 = 0 := by
    have h00 := hL₁_add 0 0
    rw [add_zero, vec_add_self] at h00
    exact h00
  set w := L₁ d₂
  have hw0 : w ≠ 0 := fun h ↦ hd₂ (L₁.injective (h.trans hL₁0.symm))
  have hw1 : w ≠ ![1, 0, 0] := fun h ↦ hd₁₂ (L₁.injective (hL₁d₁.trans h.symm))
  have hcoords : w 1 = 1 ∨ w 2 = 1 := by
    by_contra h
    push Not at h
    have h1 : w 1 = 0 := (zmod2_eq_zero_or_one (w 1)).resolve_right h.1
    have h2 : w 2 = 0 := (zmod2_eq_zero_or_one (w 2)).resolve_right h.2
    rcases zmod2_eq_zero_or_one (w 0) with h0 | h0
    · apply hw0; ext j; fin_cases j <;> simp [h0, h1, h2]
    · apply hw1; ext j; fin_cases j <;> simp [h0, h1, h2]
  have hex_S : ∃ S : Equiv.Perm (Fin 3 → ZMod 2),
      (∀ u v : Fin 3 → ZMod 2, S (u + v) = S u + S v) ∧
        S ![1, 0, 0] = ![1, 0, 0] ∧ (S w) 1 = 1 := by
    by_cases h : w 1 = 1
    · exact ⟨1, fun _ _ ↦ rfl, rfl, h⟩
    · refine ⟨{ toFun := fun v j ↦ v (Equiv.swap (1 : Fin 3) 2 j)
                invFun := fun v j ↦ v (Equiv.swap (1 : Fin 3) 2 j)
                left_inv := fun v ↦ by ext j; simp
                right_inv := fun v ↦ by ext j; simp },
        fun _ _ ↦ by ext j; rfl, ?_, ?_⟩
      · change (fun j ↦ (![1, 0, 0] : Fin 3 → ZMod 2) (Equiv.swap (1 : Fin 3) 2 j)) = ![1, 0, 0]
        decide
      · change w (Equiv.swap (1 : Fin 3) 2 1) = 1
        rw [Equiv.swap_apply_left]
        exact hcoords.resolve_left h
  obtain ⟨S, hS_add, hS_e0, hw'1⟩ := hex_S
  set w' := S w
  let fT₂ (v : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := fun j ↦
    match j.val with
    | 0 => v 0 + w' 0 * v 1
    | 1 => v 1
    | _ => v 2 + w' 2 * v 1
  let T₂ : Equiv.Perm (Fin 3 → ZMod 2) :=
    { toFun := fT₂
      invFun := fT₂
      left_inv := fun v ↦ by
        ext j; fin_cases j <;> simp [fT₂, add_assoc, zmod2_add_self]
      right_inv := fun v ↦ by
        ext j; fin_cases j <;> simp [fT₂, add_assoc, zmod2_add_self] }
  have hT₂_add : ∀ u v : Fin 3 → ZMod 2, T₂ (u + v) = T₂ u + T₂ v := fun u v ↦ by
    ext ⟨n, hj⟩
    change fT₂ (u + v) ⟨n, hj⟩ = fT₂ u ⟨n, hj⟩ + fT₂ v ⟨n, hj⟩
    match n, hj with
    | 0, _ =>
      change (u 0 + v 0) + w' 0 * (u 1 + v 1) = (u 0 + w' 0 * u 1) + (v 0 + w' 0 * v 1)
      rw [mul_add]; abel
    | 1, _ => rfl
    | 2, _ =>
      change (u 2 + v 2) + w' 2 * (u 1 + v 1) = (u 2 + w' 2 * u 1) + (v 2 + w' 2 * v 1)
      rw [mul_add]; abel
    | _ + 3, hj => omega
  have hT₂_e0 : T₂ ![1, 0, 0] = ![1, 0, 0] := by
    change fT₂ ![1, 0, 0] = ![1, 0, 0]
    ext j; fin_cases j <;> simp [fT₂]
  have hT₂_w' : T₂ w' = ![0, 1, 0] := by
    change fT₂ w' = ![0, 1, 0]
    ext j; fin_cases j <;> simp [fT₂, hw'1, zmod2_add_self]
  refine ⟨T₂ * S * L₁, fun u v ↦ by simp [Equiv.Perm.mul_apply, hL₁_add, hS_add, hT₂_add],
    ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, hL₁d₁, hS_e0, hT₂_e0]
  · simp [Equiv.Perm.mul_apply, w, w', hT₂_w']

private lemma exists_agl_map_to_basis (x : Fin 3 ↪ (Fin 3 → ZMod 2)) :
    ∃ g : Equiv.Perm.aglThreeTwo,
      g.val (x 0) = 0 ∧ g.val (x 1) = ![1, 0, 0] ∧ g.val (x 2) = ![0, 1, 0] := by
  have hd1 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (x.injective.ne (by decide))
  have hd2 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (x.injective.ne (by decide))
  have hd12 : x 1 - x 0 ≠ x 2 - x 0 := fun h ↦
    (by decide : (1 : Fin 3) ≠ 2) (x.injective (sub_left_inj.mp h))
  obtain ⟨L, hL_add, hL1, hL2⟩ := exists_add_perm_e0_e1 (x 1 - x 0) (x 2 - x 0) hd1 hd2 hd12
  have hL0 : L 0 = 0 := by
    have h00 := hL_add 0 0
    rw [add_zero, vec_add_self] at h00
    exact h00
  let σ : Equiv.Perm (Fin 3 → ZMod 2) := L * Equiv.addRight (-x 0)
  have hσ_app : ∀ v : Fin 3 → ZMod 2, σ v = L (v + -x 0) := fun _ ↦ rfl
  have hσG : σ ∈ Equiv.Perm.aglThreeTwo := by
    rw [Equiv.Perm.mem_aglThreeTwo_iff]
    intro u v w
    simp only [hσ_app]
    have hsum : u + v + w + -x 0 = (u + -x 0) + (v + -x 0) + (w + -x 0) := by
      have hx0 : -x 0 + -x 0 = 0 := vec_add_self (-x 0)
      calc u + v + w + -x 0 = u + v + w + (-x 0 + (-x 0 + -x 0)) := by rw [hx0, add_zero]
        _ = (u + -x 0) + (v + -x 0) + (w + -x 0) := by abel
    rw [hsum, hL_add, hL_add]
  refine ⟨⟨σ, hσG⟩, ?_, ?_, ?_⟩
  · change σ (x 0) = 0
    rw [hσ_app, add_neg_cancel, hL0]
  · change σ (x 1) = ![1, 0, 0]
    rw [hσ_app, ← sub_eq_add_neg, hL1]
  · change σ (x 2) = ![0, 1, 0]
    rw [hσ_app, ← sub_eq_add_neg, hL2]

/-- Hypothesis-sharpness counterexample (under standard Lean axioms) for weakening
$6$-transitivity to $3$-transitivity: the affine general linear group $\mathrm{AGL}_3(2)$ acting
on $\mathbb{F}_2^3$ (`Fin 3 → ZMod 2`) has degree $8 \ge 6$, is $3$-transitive, and does not
contain $\mathrm{Alt}(\mathbb{F}_2^3)$. -/
theorem Equiv.Perm.sharpness_three_pretransitive_agl_three_two :
    6 ≤ Fintype.card (Fin 3 → ZMod 2) ∧
      MulAction.IsMultiplyPretransitive Equiv.Perm.aglThreeTwo (Fin 3 → ZMod 2) 3 ∧
      ¬ alternatingGroup (Fin 3 → ZMod 2) ≤ Equiv.Perm.aglThreeTwo := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [MulAction.isMultiplyPretransitive_iff]
    intro x y
    obtain ⟨g₁, hg₁0, hg₁1, hg₁2⟩ := exists_agl_map_to_basis x
    obtain ⟨g₂, hg₂0, hg₂1, hg₂2⟩ := exists_agl_map_to_basis y
    refine ⟨g₂⁻¹ * g₁, Function.Embedding.ext fun i ↦ ?_⟩
    simp only [smul_apply, Subgroup.smul_def, Equiv.Perm.smul_def,
      Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_eq]
    fin_cases i
    · exact hg₁0.trans hg₂0.symm
    · exact hg₁1.trans hg₂1.symm
    · exact hg₁2.trans hg₂2.symm
  · intro hle
    let p₀ : Fin 3 → ZMod 2 := ![0, 0, 0]
    let p₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
    let p₂ : Fin 3 → ZMod 2 := ![0, 1, 0]
    let p₃ : Fin 3 → ZMod 2 := ![0, 0, 1]
    let γ : Equiv.Perm (Fin 3 → ZMod 2) := Equiv.swap p₀ p₂ * Equiv.swap p₀ p₁
    have hγA8 : γ ∈ alternatingGroup (Fin 3 → ZMod 2) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : p₀ ≠ p₂),
        Equiv.Perm.sign_swap (by decide : p₀ ≠ p₁)]
      decide
    have hγG : γ ∈ Equiv.Perm.aglThreeTwo := hle hγA8
    rw [Equiv.Perm.mem_aglThreeTwo_iff] at hγG
    have heq := hγG p₀ p₁ p₃
    have hbad : γ (p₀ + p₁ + p₃) ≠ γ p₀ + γ p₁ + γ p₃ := by decide
    exact hbad heq

private lemma alt_le_of_fixed_degree {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Equiv.Perm Ω)} (h6 : MulAction.IsMultiplyPretransitive G Ω 6)
    {d p : ℕ} (hd : Fintype.card Ω = d) (h6d : 6 ≤ d) (hp : p.Prime)
    (hdvd : p ∣ d.descFactorial 6) (hlt : d < 2 * p) (hp3 : p + 3 ≤ d) :
    alternatingGroup Ω ≤ G :=
  Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_of_prime_dvd_descFactorial
    (by decide) (by omega) h6 hp (hd ▸ hdvd) (by omega) (by omega)

private lemma not_four_pretransitive_of_card_succ_and_order_le
    {S Ω : Type*} [Group S] [Finite S] [MulAction S Ω] [Finite Ω]
    {A B : ℕ} (hA : 4 ≤ A) (hΩ : Nat.card Ω = A + 1)
    (hord : Nat.card S ≤ (A + 1) * A * B) (hB : B < (A - 1) * (A - 2))
    (h4 : MulAction.IsMultiplyPretransitive S Ω 4) : False := by
  have hle := MulAction.descFactorial_le_natCard_of_isMultiplyPretransitive
    (by omega : 4 ≤ Nat.card Ω) h4
  have hdf : (Nat.card Ω).descFactorial 4 = (A + 1) * A * ((A - 1) * (A - 2)) := by
    rw [hΩ]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.add_sub_cancel]
    have hs1 : A + 1 - 2 = A - 1 := by omega
    have hs2 : A + 1 - 3 = A - 2 := by omega
    rw [hs1, hs2]; ring
  have hpos : 0 < (A + 1) * A := Nat.mul_pos (by omega) (by omega)
  have hlt : (A + 1) * A * B < (A + 1) * A * ((A - 1) * (A - 2)) :=
    Nat.mul_lt_mul_of_pos_left hB hpos
  omega

end StandardAxiomsWitnesses

section SixTransitiveMegatheorem

universe u v

@[megatheorem_corollary]
private lemma natCard_validLieType_le_chevalleyOrder (d : TauCeti.ValidLieTypeIndex) :
    Nat.card d.Group ≤ d.val.chevalleyOrder := by
  have hcard := (TauCeti.CFSGIndex.lie d).natCard_group_eq_expectedOrder
  change Nat.card d.Group = d.chevalleyOrder / d.centerOrder at hcard
  rw [hcard]
  exact Nat.div_le_self _ _

/-- **Classification of finite $6$-transitive permutation groups** (via CFSG): every
$6$-transitive subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ of cardinality
at least $6$ contains the alternating group $\mathrm{Alt}(\Omega)$.

References: P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London
Math. Soc. **13** (1981), 1–22, Theorem 5.3 / Corollary 5.4; J. D. Dixon and B. Mortimer,
*Permutation Groups*, Springer GTM 163 (1996), Theorem 4.11B / Corollary 7.3A. -/
@[megatheorem_corollary]
theorem Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six
    {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (hΩ : 6 ≤ Fintype.card Ω)
    {G : Subgroup (Equiv.Perm Ω)} (h6 : MulAction.IsMultiplyPretransitive G Ω 6) :
    alternatingGroup Ω ≤ G := by
  by_cases hle8 : Fintype.card Ω ≤ 8
  · exact Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six_of_card_le_eight hΩ hle8 h6
  have hn9_fin : 9 ≤ Fintype.card Ω := by omega
  set n := Nat.card Ω
  have hn_eq : n = Fintype.card Ω := Nat.card_eq_fintype_card
  have hn9 : 9 ≤ n := by omega
  have : FaithfulSMul G Ω := ⟨fun {g₁ g₂} h ↦ Subtype.ext (Equiv.ext h)⟩
  have h4G : MulAction.IsMultiplyPretransitive G Ω 4 :=
    MulAction.isMultiplyPretransitive_of_le (n := 6) (by decide) (by omega : 6 ≤ Nat.card Ω)
  have h2G : MulAction.IsMultiplyPretransitive G Ω 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := 6) (by decide) (by omega : 6 ≤ Nat.card Ω)
  rcases PaperLib.MulAction.cameronPraeger_doublyTransitive (G := G) (Ω := Ω)
      (by omega : 2 ≤ Nat.card Ω) h2G with hAff | hAS
  · obtain ⟨_, _, _, _, _, _, htrSoc, hregSoc, _⟩ := hAff
    exact False.elim (MulAction.not_regular_normal_of_isMultiplyPretransitive_four
      (by omega : 5 ≤ Nat.card Ω) h4G (Subgroup.socle G) hregSoc)
  · obtain ⟨_, _, _, hAlmost, hPair, _⟩ := hAS
    let S := Subgroup.socle G
    have hSoc := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hAlmost
    have hS_nab : Group.IsNonabelianSimple S := hSoc.isNonabelianSimple
    have hS_ne : S ≠ ⊥ := fun hbot ↦ by
      have hsub : Subsingleton S := hbot ▸ inferInstanceAs (Subsingleton (⊥ : Subgroup G))
      obtain ⟨x, y, hxy⟩ := hS_nab.toNontrivial
      exact hxy (hsub.elim x y)
    have h4S : MulAction.IsMultiplyPretransitive S Ω 4 :=
      MulAction.isMultiplyPretransitive_normal_of_add_two (k := 4) (by decide)
        (by omega : 7 ≤ Nat.card Ω) h6 S hS_ne
    have : FaithfulSMul S Ω := ⟨fun {s₁ s₂} h ↦ Subtype.ext (eq_of_smul_eq_smul (M := G) h)⟩
    have h3S : MulAction.IsMultiplyPretransitive S Ω 3 :=
      MulAction.isMultiplyPretransitive_of_le (n := 4) (by decide) (by omega : 4 ≤ Nat.card Ω)
    rcases hPair with ⟨_, ⟨eS⟩⟩ | ⟨hn15, _⟩ | ⟨m, q, hm2, hmq, hn_psl, hf⟩ | ⟨hn11, _⟩ |
      ⟨hn28, _⟩ | ⟨m, hm3, hn_sp, ⟨eS⟩⟩ | ⟨q, hq3, hn_psu, ⟨eS⟩⟩ | ⟨m, hm1, hn_sz, ⟨eS⟩⟩ |
      ⟨m, hm1, hn_ree, ⟨eS⟩⟩ | ⟨s, hs, _⟩
    · let S' : Subgroup (Equiv.Perm Ω) := S.map G.subtype
      have hS'_le_G : S' ≤ G := Subgroup.map_subtype_le S
      let eSS' : S ≃* S' := S.equivMapOfInjective G.subtype (Subgroup.subtype_injective G)
      have hS'_nab : Group.IsNonabelianSimple S' := Group.IsNonabelianSimple.of_mulEquiv eSS'
      have : IsSimpleGroup S' := hS'_nab.toIsSimpleGroup
      let φ : S' →* ℤˣ := Equiv.Perm.sign.comp S'.subtype
      have hker_top : φ.ker = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_left fun hbot ↦ by
          have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
          exact hS'_nab.not_isMulCommutative ⟨⟨fun a b ↦ hinj (by simp [mul_comm])⟩⟩
      have hS'_le_alt : S' ≤ alternatingGroup Ω := fun σ hσ ↦ by
        have hm : (⟨σ, hσ⟩ : S') ∈ φ.ker := by rw [hker_top]; exact Subgroup.mem_top _
        exact Equiv.Perm.mem_alternatingGroup.mpr hm
      let eΩ : Ω ≃ Fin n := Fintype.equivFinOfCardEq hn_eq.symm
      let eAlt : alternatingGroup Ω ≃ alternatingGroup (Fin n) :=
        { toFun := fun σ ↦ ⟨Equiv.permCongr eΩ σ.val,
            Equiv.Perm.mem_alternatingGroup.mpr <| by
              rw [Equiv.Perm.sign_permCongr]; exact Equiv.Perm.mem_alternatingGroup.mp σ.property⟩
          invFun := fun τ ↦ ⟨Equiv.permCongr eΩ.symm τ.val,
            Equiv.Perm.mem_alternatingGroup.mpr <| by
              rw [Equiv.Perm.sign_permCongr]; exact Equiv.Perm.mem_alternatingGroup.mp τ.property⟩
          left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
          right_inv := fun τ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
      have hcard_eq : Nat.card (alternatingGroup Ω) ≤ Nat.card S' := by
        rw [Nat.card_congr eAlt, ← Nat.card_congr eS.toEquiv, Nat.card_congr eSS'.toEquiv]
      rw [← Subgroup.eq_of_le_of_card_ge hS'_le_alt hcard_eq]
      exact hS'_le_G
    · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn15) (by decide) (p := 11)
        (by decide) (by decide) (by decide) (by decide)
    · have : Fact q.p.Prime := ⟨q.prime_p⟩
      obtain ⟨eS⟩ := hf
      have hexp0 : q.exponent ≠ 0 := fun h0 ↦ by
        have hq2 := q.isPrimePow_card.two_le
        rw [TauCeti.PrimePower.card_def, h0, pow_zero] at hq2
        omega
      have hcardF : Nat.card (GaloisField q.p q.exponent) = q.card := by
        rw [GaloisField.card q.p q.exponent hexp0, TauCeti.PrimePower.card_def]
      rcases eq_or_lt_of_le hm2 with rfl | hm3
      · have hq4 : 4 ≤ q.card := hmq rfl
        have hn_q1 : Nat.card Ω = Nat.card (GaloisField q.p q.exponent) + 1 := by
          rw [hcardF, hn_psl]
          have hsq : q.card ^ 2 - 1 = (q.card + 1) * (q.card - 1) := by
            simpa only [one_pow] using Nat.sq_sub_sq q.card 1
          rw [hsq, Nat.mul_div_cancel _ (by omega : 0 < q.card - 1)]
        exact False.elim
          (Matrix.ProjectiveSpecialLinearGroup.not_isMultiplyPretransitive_four_fin_two_of_card_eq
            (GaloisField q.p q.exponent) (hcardF.symm ▸ hq4) hn_q1 eS h4S)
      · have hn_proj : Nat.card Ω =
            (Nat.card (GaloisField q.p q.exponent) ^ m - 1) /
              (Nat.card (GaloisField q.p q.exponent) - 1) := by
          rw [hcardF]; exact hn_psl
        exact False.elim
          (Matrix.ProjectiveSpecialLinearGroup.not_isMultiplyPretransitive_three_of_card_eq
            hm3 q.prime_p (GaloisField q.p q.exponent) hn_proj eS h3S)
    · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn11) (by decide) (p := 7)
        (by decide) (by decide) (by decide) (by decide)
    · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn28) (by decide) (p := 23)
        (by decide) (by decide) (by decide) (by decide)
    · exact False.elim (Matrix.SymplecticGroup.not_isMultiplyPretransitive_four_of_card_eq
        hm3 hn_sp rfl eS h4S)
    · have hord : Nat.card S ≤ (q.card ^ 3 + 1) * q.card ^ 3 * (q.card ^ 2 - 1) := by
        rw [Nat.card_congr eS.toEquiv]
        refine (natCard_validLieType_le_chevalleyOrder
          (PaperLib.ValidLieTypeIndex.psuThree q hq3)).trans_eq ?_
        simp only [PaperLib.ValidLieTypeIndex.psuThree_val,
          TauCeti.LieTypeIndex.chevalleyOrder_twistedA, Nat.reduceAdd, Nat.reduceMul,
          Nat.reduceDiv]
        rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by decide)]
        simp only [show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte]
        ring
      have hA : 27 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq3 3
      have hB : q.card ^ 2 - 1 < (q.card ^ 3 - 1) * (q.card ^ 3 - 2) := by
        have h1 : q.card ^ 2 < q.card ^ 3 :=
          Nat.pow_lt_pow_right (by omega : 1 < q.card) (by decide : 2 < 3)
        have h2 : q.card ^ 3 - 1 ≤ (q.card ^ 3 - 1) * (q.card ^ 3 - 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact False.elim (not_four_pretransitive_of_card_succ_and_order_le
        (by omega) hn_psu hord hB h4S)
    · set a := 2 ^ (2 * m + 1)
      have ha8 : 8 ≤ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ 2 * m + 1)
      have hord : Nat.card S ≤ (a ^ 2 + 1) * a ^ 2 * (a - 1) := by
        rw [Nat.card_congr eS.toEquiv]
        refine (natCard_validLieType_le_chevalleyOrder
          (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm1)).trans_eq ?_
        simp only [PaperLib.ValidLieTypeIndex.suzukiOfPos_val,
          TauCeti.LieTypeIndex.chevalleyOrder_suzuki]
        ring
      have hA : 64 ≤ a ^ 2 := Nat.pow_le_pow_left ha8 2
      have hB : a - 1 < (a ^ 2 - 1) * (a ^ 2 - 2) := by
        have h1 : a < a ^ 2 := by
          simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < a) (by decide : 1 < 2)
        have h2 : a ^ 2 - 1 ≤ (a ^ 2 - 1) * (a ^ 2 - 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact False.elim (not_four_pretransitive_of_card_succ_and_order_le
        (by omega) hn_sz hord hB h4S)
    · set b := 3 ^ (2 * m + 1)
      have hb27 : 27 ≤ b := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 3 ≤ 2 * m + 1)
      have hord : Nat.card S ≤ (b ^ 3 + 1) * b ^ 3 * (b - 1) := by
        rw [Nat.card_congr eS.toEquiv]
        refine (natCard_validLieType_le_chevalleyOrder
          (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm1)).trans_eq ?_
        simp only [PaperLib.ValidLieTypeIndex.reeG2OfPos_val,
          TauCeti.LieTypeIndex.chevalleyOrder_reeG2]
        ring
      have hA : 27 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb27 3
      have hB : b - 1 < (b ^ 3 - 1) * (b ^ 3 - 2) := by
        have h1 : b < b ^ 3 := by
          simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < b) (by decide : 1 < 3)
        have h2 : b ^ 3 - 1 ≤ (b ^ 3 - 1) * (b ^ 3 - 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact False.elim (not_four_pretransitive_of_card_succ_and_order_le
        (by omega) hn_ree hord hB h4S)
    · rcases hs with ⟨_, hn_sp0 | hn_sp0⟩ | ⟨_, hn_sp0⟩ | ⟨_, hn_sp0⟩ | ⟨_, hn_sp0⟩ |
          ⟨_, hn_sp0⟩ | ⟨_, hn_sp0⟩ | ⟨_, hn_sp0⟩
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 7)
          (by decide) (by decide) (by decide) (by decide)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 7)
          (by decide) (by decide) (by decide) (by decide)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 7)
          (by decide) (by decide) (by decide) (by decide)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 19)
          (by decide) (by decide) (by decide) (by decide)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 19)
          (by decide) (by decide) (by decide) (by decide)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 19)
          (by decide) (by decide) (by decide) (by decide)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 173)
          (by norm_num) (by simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; norm_num)
          (by omega) (by omega)
      · exact alt_le_of_fixed_degree h6 (hn_eq.symm.trans hn_sp0) (by decide) (p := 271)
          (by norm_num) (by simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; norm_num)
          (by omega) (by omega)

/-- `Nat.card` variant of `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six`:
every $6$-transitive subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ with
$6 \le |\Omega|$ contains $\mathrm{Alt}(\Omega)$. -/
@[megatheorem_corollary]
theorem Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six_of_natCard
    {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (hΩ : 6 ≤ Nat.card Ω)
    {G : Subgroup (Equiv.Perm Ω)} (h6 : MulAction.IsMultiplyPretransitive G Ω 6) :
    alternatingGroup Ω ≤ G :=
  Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six
    (by rwa [← Nat.card_eq_fintype_card]) h6

/-- Every $6$-transitive subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ with
$|\Omega| \ge 6$ equals either $\mathrm{Alt}(\Omega)$ or $\mathrm{Sym}(\Omega)$. -/
@[megatheorem_corollary]
theorem Equiv.Perm.eq_alternatingGroup_or_top_of_isMultiplyPretransitive_six
    {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (hΩ : 6 ≤ Fintype.card Ω)
    {G : Subgroup (Equiv.Perm Ω)} (h6 : MulAction.IsMultiplyPretransitive G Ω 6) :
    G = alternatingGroup Ω ∨ G = ⊤ := by
  have hle : alternatingGroup Ω ≤ G :=
    Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six hΩ h6
  by_cases hsub : ∀ g ∈ G, g ∈ alternatingGroup Ω
  · exact Or.inl (le_antisymm hsub hle)
  · right
    push Not at hsub
    obtain ⟨g, hgG, hgA⟩ := hsub
    have hsg : Equiv.Perm.sign g = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign g)).resolve_left
        fun h ↦ hgA (Equiv.Perm.mem_alternatingGroup.mpr h)
    rw [eq_top_iff]
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · exact hle (Equiv.Perm.mem_alternatingGroup.mpr hσ)
    · have hprod : g⁻¹ * σ ∈ alternatingGroup Ω := by
        simp only [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsg, hσ, inv_neg, inv_one,
          mul_neg, neg_mul, neg_neg, one_mul]
      simpa only [mul_inv_cancel_left] using G.mul_mem hgG (hle hprod)

/-- Action-homomorphism form of the $6$-transitive classification: whenever a group $G$ acts
$6$-transitively on a finite set $\Omega$ of cardinality at least $6$, the image of the induced
permutation homomorphism `MulAction.toPermHom G Ω` contains $\mathrm{Alt}(\Omega)$. -/
@[megatheorem_corollary]
theorem MulAction.alternatingGroup_le_range_toPermHom_of_isMultiplyPretransitive_six
    {G : Type v} {Ω : Type u} [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    (hΩ : 6 ≤ Fintype.card Ω) (h6 : MulAction.IsMultiplyPretransitive G Ω 6) :
    alternatingGroup Ω ≤ (MulAction.toPermHom G Ω).range := by
  have hrange : MulAction.IsMultiplyPretransitive (MulAction.toPermHom G Ω).range Ω 6 := by
    rw [MulAction.isMultiplyPretransitive_iff]
    intro x y
    obtain ⟨g, hg⟩ := (MulAction.isMultiplyPretransitive_iff.mp h6) x y
    refine ⟨⟨MulAction.toPermHom G Ω g, ⟨g, rfl⟩⟩, Function.Embedding.ext fun i ↦ ?_⟩
    simpa only [smul_apply, Subgroup.mk_smul, Equiv.Perm.smul_def,
      MulAction.toPermHom_apply, MulAction.toPerm_apply] using DFunLike.congr_fun hg i
  exact Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six hΩ hrange

end SixTransitiveMegatheorem
