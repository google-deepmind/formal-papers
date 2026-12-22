module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Tactic.FinCases

/-!
# Anchored Three-Cycle Generation and Conjugate Closure in Alternating Groups

This module proves anchored three-cycle generation and transitive-complement conjugate-closure
generation for finite alternating groups $\mathrm{Alt}(\Omega)$, together with indexed-supremum and
homomorphism reformulations (plus internal non-vacuity and sharpness checks on $\mathrm{Fin}\,7$
and $\mathrm{Fin}\,6$).

## Main results

- `PaperLib.Equiv.Perm.closure_swap_mul_swap_eq_alternatingGroup`,
  `PaperLib.Equiv.Perm.closure_image_swap_mul_swap_eq_alternatingGroup`,
  `PaperLib.alternatingGroup.closure_swap_mul_swap_eq_top`: anchored three-cycles
  $(p\ q\ x) = (p\ x)(p\ q)$ ($x \notin \{p, q\}$) generate $\mathrm{Alt}(\Omega)$.
- `PaperLib.alternatingGroup.three_le_card_of_inter_singleton`,
  `PaperLib.alternatingGroup.iSup_map_conj_ofSubtype_eq_closure`,
  `PaperLib.alternatingGroup.iSup_ofSubtype_smul_eq_closure`,
  `PaperLib.alternatingGroup.alternating_eq_closure_conj`,
  `PaperLib.alternatingGroup.alternating_eq_closure_conj_of_fixes_diff`,
  `PaperLib.alternatingGroup.iSup_ofSubtype_smul_eq_top`,
  `PaperLib.alternatingGroup.closure_conj_ofSubtype_hom_eq_top`: transitive-complement
  conjugate-closure generation of $\mathrm{Alt}(\Omega)$ from $\mathrm{Alt}(A)$.

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 978-0-12-749650-4.
- P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45,
  Cambridge University Press, 1999, doi:10.1017/cbo9780511623677.
- D. Coppersmith and E. K. Grossman, "Generators for Certain Alternating Groups with Applications
  to Cryptography", *SIAM Journal on Applied Mathematics* 29 (1975), no. 4, 624–627,
  doi:10.1137/0129051.
* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.Equiv.Perm

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- For any two distinct elements $p \ne q$ of a finite type $\Omega$, the set of three-cycles
`Equiv.swap p x * Equiv.swap p q` with $x \ne p$ and $x \ne q$ generates `alternatingGroup Ω`. -/
theorem closure_swap_mul_swap_eq_alternatingGroup {p q : Ω} (hpq : p ≠ q) :
    Subgroup.closure
      {σ : Equiv.Perm Ω | ∃ x : Ω, x ≠ p ∧ x ≠ q ∧ σ = Equiv.swap p x * Equiv.swap p q} =
      alternatingGroup Ω := by
  let S : Set (Equiv.Perm Ω) :=
    {σ : Equiv.Perm Ω | ∃ x : Ω, x ≠ p ∧ x ≠ q ∧ σ = Equiv.swap p x * Equiv.swap p q}
  change Subgroup.closure S = alternatingGroup Ω
  refine le_antisymm (Subgroup.closure_le _ |>.mpr ?_) ?_
  · rintro _ ⟨x, hxp, -, rfl⟩
    exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨p, x, hxp.symm, rfl⟩ ⟨p, q, hpq, rfl⟩
  · have hu : ∀ {x : Ω}, x ≠ p → Equiv.swap p x * Equiv.swap p q ∈ Subgroup.closure S := by
      intro x hxp; by_cases hxq : x = q
      · subst hxq; simp
      · exact Subgroup.subset_closure ⟨x, hxp, hxq, rfl⟩
    have huv : ∀ {x y : Ω}, x ≠ p → y ≠ p →
        Equiv.swap p x * Equiv.swap p y ∈ Subgroup.closure S := fun hxp hyp ↦ by
      simpa only [mul_inv_rev, Equiv.swap_inv, mul_assoc, Equiv.swap_mul_self_mul] using
        Subgroup.mul_mem _ (hu hxp) (Subgroup.inv_mem _ (hu hyp))
    have hswap : ∀ {τ : Equiv.Perm Ω}, τ.IsSwap → τ * Equiv.swap p q ∈ Subgroup.closure S := by
      rintro _ ⟨a, b, hab, rfl⟩; by_cases hap : a = p
      · subst hap; exact hu hab.symm
      · by_cases hbp : b = p
        · subst hbp; rw [Equiv.swap_comm]; exact hu hap
        · have hdecomp : Equiv.swap a b * Equiv.swap p q =
              (Equiv.swap p a * Equiv.swap p b) * (Equiv.swap p a * Equiv.swap p q) := by
            ext z; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; grind
          rw [hdecomp]; exact Subgroup.mul_mem _ (huv hap hbp) (hu hap)
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro g hg; obtain ⟨a, ha⟩ := hg.isCycle.nonempty_supportFinset
    have hnodup := hg.nodup_iff_mem_supportFinset.mpr ha
    rw [hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha]
    exact SetLike.mem_coe.mpr (by
      simpa only [mul_inv_rev, Equiv.swap_inv, mul_assoc, Equiv.swap_mul_self_mul] using
        Subgroup.mul_mem _ (hswap ⟨a, g a, by grind, rfl⟩)
          (Subgroup.inv_mem _ (hswap ⟨g a, g (g a), by grind, rfl⟩)))

/-- Image-set formulation of `PaperLib.Equiv.Perm.closure_swap_mul_swap_eq_alternatingGroup`. -/
theorem closure_image_swap_mul_swap_eq_alternatingGroup {p q : Ω} (hpq : p ≠ q) :
    Subgroup.closure ((fun x ↦ Equiv.swap p x * Equiv.swap p q) '' {x : Ω | x ≠ p ∧ x ≠ q}) =
      alternatingGroup Ω := by
  rw [← closure_swap_mul_swap_eq_alternatingGroup hpq]
  congr 1; ext σ; simp only [Set.mem_image, Set.mem_ofPred_eq]; grind

end PaperLib.Equiv.Perm

namespace PaperLib.alternatingGroup

/-- If `(A : Set Ω) ∩ B = {ω}` and `(A : Set Ω) \ {ω}` contains two distinct elements, then
`3 ≤ A.card`. -/
theorem three_le_card_of_inter_singleton {Ω : Type*} {A : Finset Ω} {B : Set Ω} {ω : Ω}
    (hAB_inter : (A : Set Ω) ∩ B = {ω})
    (hpq : ∃ p ∈ (A : Set Ω) \ {ω}, ∃ q ∈ (A : Set Ω) \ {ω}, p ≠ q) : 3 ≤ A.card := by
  classical
  have hω : ω ∈ (A : Set Ω) ∩ B := hAB_inter ▸ Set.mem_singleton ω
  obtain ⟨p, ⟨hpA, hpω⟩, q, ⟨hqA, hqω⟩, hne⟩ := hpq
  have hsub : ({p, q, ω} : Finset Ω) ⊆ A := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_coe.mp hpA
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_coe.mp hqA
      · exact Finset.mem_singleton.mp hz ▸ Finset.mem_coe.mp hω.1
  have hcard : ({p, q, ω} : Finset Ω).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Set.notMem_singleton_iff.mp hqω)]
    simp [hne, Set.notMem_singleton_iff.mp hpω]
  exact hcard ▸ Finset.card_le_card hsub

private lemma conj_swap_eq {Ω : Type*} [DecidableEq Ω] (π : Equiv.Perm Ω) (a b : Ω) :
    π * Equiv.swap a b * π⁻¹ = Equiv.swap (π a) (π b) := by
  ext z; simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
  grind [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

section FiniteCarrier

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Subtype formulation of anchored three-cycle generation inside `alternatingGroup Ω`. -/
theorem closure_swap_mul_swap_eq_top {p q : Ω} (hpq : p ≠ q) :
    Subgroup.closure
      {σ : alternatingGroup Ω |
        ∃ x : Ω, x ≠ p ∧ x ≠ q ∧ (σ : Equiv.Perm Ω) = Equiv.swap p x * Equiv.swap p q} = ⊤ := by
  rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]
  refine Eq.trans ?_ (PaperLib.Equiv.Perm.closure_swap_mul_swap_eq_alternatingGroup hpq)
  congr 1; ext τ; simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨_, _, ⟨x, hxp, hxq, rfl⟩, rfl⟩; exact ⟨x, hxp, hxq, rfl⟩
  · rintro ⟨x, hxp, hxq, rfl⟩
    exact ⟨_, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨p, x, hxp.symm, rfl⟩ ⟨p, q, hpq, rfl⟩,
      ⟨x, hxp, hxq, rfl⟩, rfl⟩

private lemma swap_mul_swap_mem_range_ofSubtype {A : Finset Ω} {p q y : Ω}
    (hpA : p ∈ A) (hqA : q ∈ A) (hyA : y ∈ A) (hyp : y ≠ p) (hpq : p ≠ q) :
    (⟨Equiv.swap p y * Equiv.swap p q,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨p, y, hyp.symm, rfl⟩ ⟨p, q, hpq, rfl⟩⟩ :
        alternatingGroup Ω) ∈ (alternatingGroup.ofSubtype A).range := by
  rw [alternatingGroup.mem_range_ofSubtype_iff]; intro z hz
  rw [Equiv.Perm.mem_supportFinset_iff] at hz; by_contra hzA
  apply hz; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hpA hzA).symm
    (ne_of_mem_of_not_mem hqA hzA).symm]
  exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hpA hzA).symm
    (ne_of_mem_of_not_mem hyA hzA).symm

/-- The indexed supremum of `G`-conjugates of `(alternatingGroup.ofSubtype A).range` coincides with
the subgroup closure of the set of all individual conjugates `g * k * g⁻¹`. -/
theorem iSup_map_conj_ofSubtype_eq_closure (A : Finset Ω) (G : Subgroup (alternatingGroup Ω)) :
    (⨆ g ∈ G, (alternatingGroup.ofSubtype A).range.map (MulAut.conj g).toMonoidHom) =
      Subgroup.closure {h : alternatingGroup Ω |
        ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} := by
  refine le_antisymm ?_ ?_
  · rw [iSup₂_le_iff]; rintro g hg _ ⟨k, hk, rfl⟩; exact Subgroup.subset_closure ⟨g, hg, k, hk, rfl⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨g, hg, k, hk, rfl⟩
    exact SetLike.mem_coe.mpr
      (Subgroup.mem_iSup_of_mem g (Subgroup.mem_iSup_of_mem hg ⟨k, hk, rfl⟩))

/-- The indexed supremum of `(alternatingGroup.ofSubtype (g • A)).range` over `g ∈ G` equals the
subgroup closure of all `G`-conjugates of `(alternatingGroup.ofSubtype A).range`. -/
theorem iSup_ofSubtype_smul_eq_closure (A : Finset Ω) (G : Subgroup (alternatingGroup Ω)) :
    (⨆ g ∈ G, (alternatingGroup.ofSubtype (g • A)).range) =
      Subgroup.closure {h : alternatingGroup Ω |
        ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} := by
  rw [← iSup_map_conj_ofSubtype_eq_closure]
  simp_rw [← alternatingGroup.conj_smul_range_ofSubtype]; rfl

/-- **Conjugate-closure generation of the alternating group**: let $A \subseteq \Omega$ be a finite
subset and $B \subseteq \Omega$ satisfy $A \cup B = \Omega$ and $A \cap B = \{\omega\}$ (whence
$|A| \ge 3$ by `PaperLib.alternatingGroup.three_le_card_of_inter_singleton`). If
$G \le \mathrm{Alt}(\Omega)$ fixes two distinct elements of $A \setminus \{\omega\}$ and acts
transitively on $B$, then the $G$-conjugates of `(alternatingGroup.ofSubtype A).range` generate
`⊤`. -/
theorem alternating_eq_closure_conj {A : Finset Ω} {B : Set Ω} {ω : Ω}
    {G : Subgroup (alternatingGroup Ω)}
    (hAB_union : (A : Set Ω) ∪ B = Set.univ) (hAB_inter : (A : Set Ω) ∩ B = {ω})
    (hfix : ∃ p ∈ (A : Set Ω) \ {ω}, ∃ q ∈ (A : Set Ω) \ {ω},
      p ≠ q ∧ ∀ g ∈ G, (g : Equiv.Perm Ω) p = p ∧ (g : Equiv.Perm Ω) q = q)
    (htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ G, (g : Equiv.Perm Ω) x = y) :
    Subgroup.closure {h : alternatingGroup Ω |
      ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} = ⊤ := by
  obtain ⟨p, ⟨hpA_set, hpω_set⟩, q, ⟨hqA_set, _⟩, hpq, hgfix⟩ := hfix
  have hpA : p ∈ A := Finset.mem_coe.mp hpA_set
  have hqA : q ∈ A := Finset.mem_coe.mp hqA_set
  have hpω : p ≠ ω := Set.notMem_singleton_iff.mp hpω_set
  have hω : ω ∈ (A : Set Ω) ∩ B := hAB_inter ▸ Set.mem_singleton ω
  rw [eq_top_iff, ← closure_swap_mul_swap_eq_top hpq, Subgroup.closure_le]
  rintro σ ⟨x, hxp, -, hσ⟩
  rcases (hAB_union ▸ Set.mem_univ x : x ∈ (A : Set Ω) ∪ B) with hxA_set | hxB
  · have hk : σ ∈ (alternatingGroup.ofSubtype A).range := by
      convert swap_mul_swap_mem_range_ofSubtype hpA hqA (Finset.mem_coe.mp hxA_set) hxp hpq using 1
      exact Subtype.ext hσ
    exact Subgroup.subset_closure ⟨1, G.one_mem, σ, hk, by simp⟩
  · obtain ⟨g, hgG, hgω⟩ := htrans ω hω.2 x hxB
    obtain ⟨hgp, hgq⟩ := hgfix g hgG
    let k₀ : alternatingGroup Ω :=
      ⟨Equiv.swap p ω * Equiv.swap p q,
        Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨p, ω, hpω, rfl⟩ ⟨p, q, hpq, rfl⟩⟩
    have hk₀ := swap_mul_swap_mem_range_ofSubtype hpA hqA (Finset.mem_coe.mp hω.1) hpω.symm hpq
    refine Subgroup.subset_closure ⟨g, hgG, k₀, hk₀, Subtype.ext ?_⟩
    have hmul : (g : Equiv.Perm Ω) * (Equiv.swap p ω * Equiv.swap p q) * (g : Equiv.Perm Ω)⁻¹ =
        ((g : Equiv.Perm Ω) * Equiv.swap p ω * (g : Equiv.Perm Ω)⁻¹) *
          ((g : Equiv.Perm Ω) * Equiv.swap p q * (g : Equiv.Perm Ω)⁻¹) := by group
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, k₀, hσ, hmul, conj_swap_eq, hgp, hgq, hgω]

/-- Specialization of `PaperLib.alternatingGroup.alternating_eq_closure_conj` when `3 ≤ A.card` and
`G` fixes `(A : Set Ω) \ {ω}` pointwise. -/
theorem alternating_eq_closure_conj_of_fixes_diff {A : Finset Ω} {B : Set Ω} {ω : Ω}
    {G : Subgroup (alternatingGroup Ω)}
    (hAB_union : (A : Set Ω) ∪ B = Set.univ) (hAB_inter : (A : Set Ω) ∩ B = {ω})
    (hA : 3 ≤ A.card) (hfix : ∀ g ∈ G, ∀ a ∈ (A : Set Ω) \ {ω}, (g : Equiv.Perm Ω) a = a)
    (htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ G, (g : Equiv.Perm Ω) x = y) :
    Subgroup.closure {h : alternatingGroup Ω |
      ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} = ⊤ := by
  have hωA : ω ∈ A := Finset.mem_coe.mp (hAB_inter ▸ Set.mem_singleton ω).1
  have hcard : 1 < (A.erase ω).card := by have := Finset.card_erase_of_mem hωA; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hpω, hpA⟩ := Finset.mem_erase.mp hp; obtain ⟨hqω, hqA⟩ := Finset.mem_erase.mp hq
  have hp_d : p ∈ (A : Set Ω) \ {ω} := ⟨Finset.mem_coe.mpr hpA, Set.notMem_singleton_iff.mpr hpω⟩
  have hq_d : q ∈ (A : Set Ω) \ {ω} := ⟨Finset.mem_coe.mpr hqA, Set.notMem_singleton_iff.mpr hqω⟩
  exact alternating_eq_closure_conj hAB_union hAB_inter
    ⟨p, hp_d, q, hq_d, hpq, fun g hg ↦ ⟨hfix g hg p hp_d, hfix g hg q hq_d⟩⟩ htrans

/-- Indexed-supremum formulation of `PaperLib.alternatingGroup.alternating_eq_closure_conj`. -/
theorem iSup_ofSubtype_smul_eq_top {A : Finset Ω} {B : Set Ω} {ω : Ω}
    {G : Subgroup (alternatingGroup Ω)}
    (hAB_union : (A : Set Ω) ∪ B = Set.univ) (hAB_inter : (A : Set Ω) ∩ B = {ω})
    (hfix : ∃ p ∈ (A : Set Ω) \ {ω}, ∃ q ∈ (A : Set Ω) \ {ω},
      p ≠ q ∧ ∀ g ∈ G, (g : Equiv.Perm Ω) p = p ∧ (g : Equiv.Perm Ω) q = q)
    (htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ G, (g : Equiv.Perm Ω) x = y) :
    (⨆ g ∈ G, (alternatingGroup.ofSubtype (g • A)).range) = ⊤ :=
  (iSup_ofSubtype_smul_eq_closure A G).trans
    (alternating_eq_closure_conj hAB_union hAB_inter hfix htrans)

/-- Homomorphism formulation of `PaperLib.alternatingGroup.alternating_eq_closure_conj` for
`φ : H →* alternatingGroup Ω`. -/
theorem closure_conj_ofSubtype_hom_eq_top {H : Type*} [Group H]
    {A : Finset Ω} {B : Set Ω} {ω : Ω} (φ : H →* alternatingGroup Ω)
    (hAB_union : (A : Set Ω) ∪ B = Set.univ) (hAB_inter : (A : Set Ω) ∩ B = {ω})
    (hfix : ∃ p ∈ (A : Set Ω) \ {ω}, ∃ q ∈ (A : Set Ω) \ {ω},
      p ≠ q ∧ ∀ γ : H, (φ γ : Equiv.Perm Ω) p = p ∧ (φ γ : Equiv.Perm Ω) q = q)
    (htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ γ : H, (φ γ : Equiv.Perm Ω) x = y) :
    Subgroup.closure {h : alternatingGroup Ω |
      ∃ (γ : H) (k : alternatingGroup A),
        h = φ γ * alternatingGroup.ofSubtype A k * (φ γ)⁻¹} = ⊤ := by
  obtain ⟨p, hp, q, hq, hpq, hγfix⟩ := hfix
  have hmain : Subgroup.closure {h : alternatingGroup Ω |
      ∃ g ∈ φ.range, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} = ⊤ := by
    refine alternating_eq_closure_conj hAB_union hAB_inter ⟨p, hp, q, hq, hpq, ?_⟩ ?_
    · rintro _ ⟨γ, rfl⟩; exact hγfix γ
    · intro x hx y hy; obtain ⟨γ, hγ⟩ := htrans x hx y hy; exact ⟨φ γ, ⟨γ, rfl⟩, hγ⟩
  rw [← hmain]; congr 1; ext h; constructor
  · rintro ⟨γ, k, rfl⟩; exact ⟨φ γ, ⟨γ, rfl⟩, alternatingGroup.ofSubtype A k, ⟨k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, rfl⟩, _, ⟨k, rfl⟩, rfl⟩; exact ⟨γ, k, rfl⟩

end FiniteCarrier

/-- Concrete positive realization on `Fin 7`: for `A = {0, 1, 2, 3, 4, 5}`, `B = {5, 6}`, `ω = 5`,
and `G` generated by `(3 4)(5 6)`, the `G`-conjugates of `(alternatingGroup.ofSubtype A).range`
generate `⊤ : Subgroup (alternatingGroup (Fin 7))`. -/
private theorem closure_conj_fin_seven_eq_top :
    let A : Finset (Fin 7) := {0, 1, 2, 3, 4, 5}
    let g₀ : alternatingGroup (Fin 7) :=
      ⟨Equiv.swap 3 4 * Equiv.swap 5 6, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let G : Subgroup (alternatingGroup (Fin 7)) := Subgroup.zpowers g₀
    Subgroup.closure {h : alternatingGroup (Fin 7) |
      ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} = ⊤ := by
  intro A g₀ G
  have hfix : ∃ p ∈ (A : Set (Fin 7)) \ {5}, ∃ q ∈ (A : Set (Fin 7)) \ {5},
      p ≠ q ∧ ∀ g ∈ G, (g : Equiv.Perm (Fin 7)) p = p ∧ (g : Equiv.Perm (Fin 7)) q = q := by
    refine ⟨0, by simp [A], 1, by simp [A], by decide, fun g ⟨n, hgn⟩ ↦ hgn ▸ ⟨?_, ?_⟩⟩
    · exact Subgroup.zpow_mem _
        (by decide : g₀ ∈ MulAction.stabilizer (alternatingGroup (Fin 7)) (0 : Fin 7)) n
    · exact Subgroup.zpow_mem _
        (by decide : g₀ ∈ MulAction.stabilizer (alternatingGroup (Fin 7)) (1 : Fin 7)) n
  refine alternating_eq_closure_conj (B := ({5, 6} : Set (Fin 7)))
    (by ext x; fin_cases x <;> simp [A]) (by ext x; fin_cases x <;> simp [A]) hfix ?_
  rintro x (rfl | rfl) y (rfl | rfl)
  · exact ⟨1, G.one_mem, rfl⟩
  · exact ⟨g₀, Subgroup.mem_zpowers g₀, by decide⟩
  · exact ⟨g₀, Subgroup.mem_zpowers g₀, by decide⟩
  · exact ⟨1, G.one_mem, rfl⟩

/-- Sharpness counterexample on `Fin 7` for transitivity on `B`: the nontrivial subgroup generated
by `(2 4 3)` satisfies all other hypotheses for `A = {0, 1, 2, 3, 4, 5}` and `B = {5, 6}`, yet fails
transitivity on `B` and generates a proper subgroup of `alternatingGroup (Fin 7)`. -/
private theorem closure_conj_fin_seven_ne_top_of_not_transitive :
    let A : Finset (Fin 7) := {0, 1, 2, 3, 4, 5}
    let B : Set (Fin 7) := {5, 6}
    let g₁ : alternatingGroup (Fin 7) :=
      ⟨Equiv.swap 2 3 * Equiv.swap 2 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let G : Subgroup (alternatingGroup (Fin 7)) := Subgroup.zpowers g₁
    (A : Set (Fin 7)) ∪ B = Set.univ ∧ (A : Set (Fin 7)) ∩ B = {5} ∧ 3 ≤ A.card ∧ g₁ ≠ 1 ∧
      (∃ p ∈ (A : Set (Fin 7)) \ {5}, ∃ q ∈ (A : Set (Fin 7)) \ {5},
        p ≠ q ∧ ∀ g ∈ G, (g : Equiv.Perm (Fin 7)) p = p ∧ (g : Equiv.Perm (Fin 7)) q = q) ∧
      Subgroup.closure {h : alternatingGroup (Fin 7) |
        ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} ≠ ⊤ := by
  intro A B g₁ G
  refine ⟨by ext x; fin_cases x <;> simp [A, B], by ext x; fin_cases x <;> simp [A, B],
    by decide, by decide, ?_, fun htop ↦ ?_⟩
  · refine ⟨0, by simp [A], 1, by simp [A], by decide, fun g ⟨n, hgn⟩ ↦ hgn ▸ ⟨?_, ?_⟩⟩
    · exact Subgroup.zpow_mem _
        (by decide : g₁ ∈ MulAction.stabilizer (alternatingGroup (Fin 7)) (0 : Fin 7)) n
    · exact Subgroup.zpow_mem _
        (by decide : g₁ ∈ MulAction.stabilizer (alternatingGroup (Fin 7)) (1 : Fin 7)) n
  · have hle : Subgroup.closure {h : alternatingGroup (Fin 7) |
          ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} ≤
        MulAction.stabilizer (alternatingGroup (Fin 7)) (6 : Fin 7) := by
      rw [Subgroup.closure_le]; rintro _ ⟨g, ⟨n, rfl⟩, k, hk, rfl⟩
      have hg_six := Subgroup.zpow_mem _
        (by decide : g₁ ∈ MulAction.stabilizer (alternatingGroup (Fin 7)) (6 : Fin 7)) n
      have hk_six : k ∈ MulAction.stabilizer (alternatingGroup (Fin 7)) (6 : Fin 7) := by
        rw [alternatingGroup.mem_range_ofSubtype_iff] at hk
        rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]
        by_contra hne; have hmem : (6 : Fin 7) ∈ A := hk (Equiv.Perm.mem_supportFinset_iff.mpr hne)
        revert hmem; decide
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg_six hk_six) (Subgroup.inv_mem _ hg_six)
    have hw := (htop ▸ hle) (Subgroup.mem_top (⟨Equiv.swap 0 1 * Equiv.swap 0 6,
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ : alternatingGroup (Fin 7)))
    revert hw; decide

/-- Sharpness counterexample on `Fin 6` for the fixed-point hypothesis on `A \ {ω}`: for
`A = {0, 1, 2}` and `B = {2, 3, 4, 5}`, the imprimitive subgroup `G` generated by `(3 4 5)` and
`(0 1)(0 3)(1 4)(2 5)` acts transitively on `B`, yet its conjugates of
`(alternatingGroup.ofSubtype A).range` generate a proper subgroup of `alternatingGroup (Fin 6)`. -/
private theorem closure_conj_fin_six_ne_top_of_not_fixes_two :
    let A : Finset (Fin 6) := {0, 1, 2}
    let B : Set (Fin 6) := {2, 3, 4, 5}
    let u : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 3 5 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let s : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 0 1 * (Equiv.swap 0 3 * (Equiv.swap 1 4 * Equiv.swap 2 5)),
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let G : Subgroup (alternatingGroup (Fin 6)) := Subgroup.closure {u, s}
    (A : Set (Fin 6)) ∪ B = Set.univ ∧ (A : Set (Fin 6)) ∩ B = {2} ∧ 3 ≤ A.card ∧
      (∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ G, (g : Equiv.Perm (Fin 6)) x = y) ∧
      Subgroup.closure {h : alternatingGroup (Fin 6) |
        ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} ≠ ⊤ := by
  intro A B u s G
  refine ⟨by ext x; fin_cases x <;> simp [A, B], by ext x; fin_cases x <;> simp [A, B],
    by decide, ?_, fun htop ↦ ?_⟩
  · -- Transitivity of `G` on `B = {2, 3, 4, 5}`
    have hu : u ∈ G := Subgroup.subset_closure (by simp)
    have hs : s ∈ G := Subgroup.subset_closure (by simp)
    have h2 : ∀ y ∈ B, ∃ g ∈ G, (g : Equiv.Perm (Fin 6)) 2 = y := by
      rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨u * s, G.mul_mem hu hs, by decide⟩
      · exact ⟨u * (u * s), G.mul_mem hu (G.mul_mem hu hs), by decide⟩
      · exact ⟨s, hs, by decide⟩
    intro x hx y hy; obtain ⟨gx, hgx, rfl⟩ := h2 x hx; obtain ⟨gy, hgy, rfl⟩ := h2 y hy
    exact ⟨gy * gx⁻¹, G.mul_mem hgy (G.inv_mem hgx), by simp⟩
  · -- Block preservation for `G` and its conjugates of `ofSubtype A`
    have hG : ∀ g ∈ G, (∀ x : Fin 6, ((g : Equiv.Perm (Fin 6)) x).val < 3 ↔ x.val < 3) ∨
        (∀ x : Fin 6, ((g : Equiv.Perm (Fin 6)) x).val < 3 ↔ ¬ x.val < 3) := fun g hg ↦ by
      refine Subgroup.closure_induction ?_ (Or.inl fun _ ↦ Iff.rfl) ?_ ?_ hg
      · rintro x (rfl | rfl)
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
      · intro x y _ _ ihx ihy
        simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        rcases ihx with hx | hx <;> rcases ihy with hy | hy
        · exact Or.inl fun z ↦ (hx _).trans (hy z)
        · exact Or.inr fun z ↦ (hx _).trans (hy z)
        · exact Or.inr fun z ↦ by have := hx ((y : Equiv.Perm (Fin 6)) z); have := hy z; tauto
        · exact Or.inl fun z ↦ by have := hx ((y : Equiv.Perm (Fin 6)) z); have := hy z; tauto
      · intro x _ ihx
        let y' : Fin 6 → Fin 6 := fun z ↦ (x⁻¹ : alternatingGroup (Fin 6)).val z
        have hs' : ∀ z : Fin 6, (x : Equiv.Perm (Fin 6)) (y' z) = z := fun z ↦ by simp [y']
        rcases ihx with hx | hx
        · exact Or.inl fun z ↦ by have h := hx (y' z); rw [hs'] at h; tauto
        · exact Or.inr fun z ↦ by have h := hx (y' z); rw [hs'] at h; tauto
    have hfix : ∀ h ∈ Subgroup.closure {h : alternatingGroup (Fin 6) |
          ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹},
        ∀ z : Fin 6, ((h : Equiv.Perm (Fin 6)) z).val < 3 ↔ z.val < 3 := fun h hh ↦ by
      refine Subgroup.closure_induction ?_ (fun _ ↦ Iff.rfl)
        (fun _ _ _ _ ih1 ih2 z ↦ (ih1 _).trans (ih2 z))
        (fun x _ ih z ↦ by simpa using (ih ((x⁻¹ : alternatingGroup (Fin 6)).val z)).symm) hh
      rintro _ ⟨g, hg, _, ⟨k₀, rfl⟩, rfl⟩ z
      have hk_p : ∀ w : Fin 6,
          ((alternatingGroup.ofSubtype A k₀ : Equiv.Perm (Fin 6)) w).val < 3 ↔ w.val < 3 := by
        revert k₀; decide
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply]
      let z' : Fin 6 := (g⁻¹ : alternatingGroup (Fin 6)).val z
      have hgz : (g : Equiv.Perm (Fin 6)) z' = z := by simp [z']
      rcases hG g hg with hg1 | hg2
      · have h1 := hg1 ((alternatingGroup.ofSubtype A k₀ : Equiv.Perm (Fin 6)) z')
        have h2 := hk_p z'; have h3 := hg1 z'; rw [hgz] at h3; tauto
      · have h1 := hg2 ((alternatingGroup.ofSubtype A k₀ : Equiv.Perm (Fin 6)) z')
        have h2 := hk_p z'; have h3 := hg2 z'; rw [hgz] at h3; tauto
    let w : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 0 3 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hw := hfix w (htop ▸ Subgroup.mem_top w) 1
    revert hw; decide

end PaperLib.alternatingGroup
