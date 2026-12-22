module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Regular Subgroups of the Group Holomorph

This module develops the structural theory of regular subgroups of the group holomorph
$\mathrm{Hol}(G) = G \rtimes \mathrm{Aut}(G)$ (`Holomorph G`), built over
`PaperLib.GroupTheory.Holomorph.Basic` and `MulAction.IsRegular`
(`PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle`).

For any subgroup $H \le \mathrm{Hol}(G)$, the orbit of $1 \in G$ under the Cayley-affine action
$(g, \alpha) \cdot x = g \cdot \alpha(x)$ is the image of $H$ under the first-coordinate
projection $\pi_G(g, \alpha) = g$, while the stabilizer of $1$ in $H$ is $H \cap A(G)$ where
$A(G) = \{(1, \alpha) \mid \alpha \in \mathrm{Aut}(G)\}$. From this orbit-stabilizer dictionary we
establish:

1. **Orbit-stabilizer counting and surjective-projection criterion**: for finite $G$,
   $|H| = |\pi_G(H)| \cdot |H \cap A(G)|$, whence $\pi_G|_H$ is surjective if and only if
   $|H| = |G| \cdot |H \cap A(G)|$, yielding a necessary condition for $H$ to contain a regular
   subgroup.
2. **Regular subgroups and the two-out-of-three characterization**: for an arbitrary group $G$,
   regularity of $H$ on $G$ is equivalent to bijectivity of $\pi_G|_H$, to unique solubility of
   $h \cdot x = 1$ for every $x \in G$, and to $H \cap A(G) = \bot$ together with surjectivity of
   $\pi_G|_H$. When $G$ is finite, any two of $|H| = |G|$, $H \cap A(G) = \bot$, and surjectivity
   of $\pi_G|_H$ imply the third and regularity of $H$.
3. **The $\lambda$-map parametrization**: every regular subgroup $H \le \mathrm{Hol}(G)$ has the
   unique graph presentation $H = \{(g, \lambda_g) \mid g \in G\}$, where $\lambda : G \to
   \mathrm{Aut}(G)$ satisfies $\lambda_1 = \mathrm{id}_G$,
   $\lambda_{g \cdot \lambda_g(k)} = \lambda_g \circ \lambda_k$, and
   $\lambda_g^{-1} = \lambda_{\lambda_g^{-1}(g^{-1})}$.
4. **Holomorph conjugation reduces to $\mathrm{Aut}(G)$-conjugation**: every $\mathrm{Hol}(G)$-
   conjugate of a regular subgroup $H$ is again regular and coincides with an $A(G)$-conjugate of
   $H$, with transformed $\lambda$-map
   $k \mapsto \beta \circ \lambda_{\beta^{-1}(k)} \circ \beta^{-1}$.
5. **Sylow $p$-subgroup reduction**: when $G$ is a finite $p$-group and
   $P \in \mathrm{Syl}_p(\mathrm{Hol}(G))$, every regular subgroup of $\mathrm{Hol}(G)$ is
   conjugate—even by an element of $A(G)$—to a regular subgroup contained in $P$.
6. **Canonical witnesses**: left translations `translationSubgroup G` and opposing right
   translations `(rightRegHom G).range` are regular for every group $G$, whereas `autSubgroup` on
   `Multiplicative (ZMod 3)` is non-regular.

## Main declarations

* `Holomorph.projLeft`, `Holomorph.projLeft_eq_smul_one`: first-coordinate projection
  $\pi_G : \mathrm{Hol}(G) \to G$.
* `Holomorph.orbit_one_eq_image_projLeft`, `Holomorph.stabilizer_one_map_subtype`,
  `Holomorph.natCard_subgroup_eq_mul_natCard_inf_autSubgroup`,
  `Holomorph.surjective_projLeft_restrict_iff`: orbit-stabilizer counting formula and
  surjective-projection criterion.
* `Holomorph.IsRegularSubgroup`, `Holomorph.isRegularSubgroup_iff_existsUnique_smul`,
  `Holomorph.isRegularSubgroup_iff_existsUnique_smul_eq_one`,
  `Holomorph.isRegularSubgroup_iff_bijective_projLeft`,
  `Holomorph.isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft`:
  regular subgroups of $\mathrm{Hol}(G)$ and general characterizations.
* `Holomorph.isRegularSubgroup_of_natCard_eq_of_inf_autSubgroup_eq_bot`,
  `Holomorph.isRegularSubgroup_of_natCard_eq_of_surjective_projLeft`,
  `Holomorph.isRegularSubgroup_of_inf_autSubgroup_eq_bot_of_surjective_projLeft`:
  finite two-out-of-three characterization of regular subgroups.
* `Holomorph.IsRegularSubgroup.projLeftEquiv`, `Holomorph.IsRegularSubgroup.lambda`,
  `Holomorph.IsRegularSubgroup.mem_iff_eq_mk_lambda`, `Holomorph.IsRegularSubgroup.lambda_one`,
  `Holomorph.IsRegularSubgroup.lambda_mul_apply`, `Holomorph.IsRegularSubgroup.lambda_inv`:
  the graph parametrization $H = \{(g, \lambda_g) \mid g \in G\}$ and cocycle identities.
* `Holomorph.IsRegularSubgroup.conj`, `Holomorph.IsRegularSubgroup.exists_aut_conj_eq`,
  `Holomorph.IsRegularSubgroup.conj_inr_lambda`,
  `Holomorph.IsRegularSubgroup.exists_holomorph_conj_iff_exists_aut_conj`:
  regularity preservation and reduction of $\mathrm{Hol}(G)$-conjugation to
  $\mathrm{Aut}(G)$-conjugation.
* `Holomorph.IsRegularSubgroup.isPGroup`, `Holomorph.IsRegularSubgroup.exists_conj_le_sylow`,
  `Holomorph.IsRegularSubgroup.exists_aut_conj_le_sylow`:
  Sylow $p$-subgroup reduction for regular subgroups of finite $p$-groups.
* `Holomorph.isRegularSubgroup_translationSubgroup`,
  `Holomorph.isRegularSubgroup_range_rightRegHom`,
  `Holomorph.not_isRegularSubgroup_autSubgroup_zmod_three`:
  canonical positive and negative witnesses.

## References

* A. Ballester-Bolinches, R. Esteban-Romero, V. Pérez-Calabuig, *Enumeration of left braces with
  additive group $C_4 \times C_4 \times C_4$*, arXiv:2210.12823 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Holomorph

/-! ### 1. First-coordinate projection and orbit-stabilizer counting -/

section ProjLeft

variable {G : Type*} [Group G]

/-- The first-coordinate projection $\pi_G : \mathrm{Hol}(G) \to G$ sending $(g, \alpha)$ to $g$.
(This is a set map and in general not a group homomorphism.) -/
def projLeft (z : Holomorph G) : G := z.left

/-- Definitional equality for `Holomorph.projLeft`. -/
theorem projLeft_def (z : Holomorph G) : projLeft z = z.left := rfl

@[simp, grind =]
theorem projLeft_apply (g : G) (α : MulAut G) :
    projLeft (SemidirectProduct.mk g α : Holomorph G) = g := rfl

@[simp, grind =]
theorem projLeft_one : projLeft (1 : Holomorph G) = 1 := rfl

@[simp, grind =]
theorem projLeft_inl (g : G) : projLeft (SemidirectProduct.inl g : Holomorph G) = g := rfl

@[simp, grind =]
theorem projLeft_inr (α : MulAut G) : projLeft (SemidirectProduct.inr α : Holomorph G) = 1 := rfl

/-- The projection `projLeft z` equals the Cayley-affine action of `z` on `1 : G`. -/
theorem projLeft_eq_smul_one (z : Holomorph G) : projLeft z = z • (1 : G) := by
  simp [projLeft_def, smul_def]

/-- For any subgroup `H ≤ Holomorph G`, the orbit of `1 : G` under `H` equals the image of `H`
under `projLeft`. -/
theorem orbit_one_eq_image_projLeft (H : Subgroup (Holomorph G)) :
    MulAction.orbit H (1 : G) = projLeft '' (H : Set (Holomorph G)) := by
  ext x
  simp only [MulAction.mem_orbit_iff, Set.mem_image, SetLike.mem_coe, Subtype.exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, projLeft_eq_smul_one z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (projLeft_eq_smul_one z).symm⟩

/-- Pushing the stabilizer of `1 : G` in `H` forward into `Holomorph G` yields `H ⊓ autSubgroup G`.
-/
theorem stabilizer_one_map_subtype (H : Subgroup (Holomorph G)) :
    (MulAction.stabilizer H (1 : G)).map H.subtype = H ⊓ autSubgroup G := by
  ext z
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, Subgroup.coe_subtype,
    Subgroup.mem_inf, mem_autSubgroup_iff, Subtype.exists]
  constructor
  · rintro ⟨w, hw, hstab, rfl⟩
    refine ⟨hw, ?_⟩
    have h1 : w • (1 : G) = 1 := hstab
    simpa [smul_def] using h1
  · rintro ⟨hzH, hzA⟩
    refine ⟨z, hzH, ?_, rfl⟩
    change z • (1 : G) = 1
    simp [smul_def, hzA]

/-- The natural cardinality of the stabilizer of `1 : G` in `H` equals
`Nat.card ↥(H ⊓ autSubgroup G)`. -/
theorem natCard_stabilizer_one (H : Subgroup (Holomorph G)) :
    Nat.card (MulAction.stabilizer H (1 : G)) = Nat.card ↥(H ⊓ autSubgroup G) := by
  rw [← stabilizer_one_map_subtype H]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv

/-- For a subgroup `H ≤ Holomorph G`, injectivity of `projLeft` on `H` is equivalent to
`H ⊓ autSubgroup G = ⊥`. -/
theorem injective_projLeft_restrict_iff (H : Subgroup (Holomorph G)) :
    Function.Injective (fun h : H ↦ projLeft h.val) ↔ H ⊓ autSubgroup G = ⊥ := by
  constructor
  · intro hinj
    rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_inf, mem_autSubgroup_iff] at hz
    have hEq : (⟨z, hz.1⟩ : H) = 1 := hinj (by simpa [projLeft_def] using hz.2)
    exact congrArg Subtype.val hEq
  · intro hbot a b hab
    have hleft : (a⁻¹ * b).val.left = 1 := by
      have h1 : a.val.left = b.val.left := hab
      have hmul : (a⁻¹ * b).val.left = a.val.right⁻¹ a.val.left⁻¹ * a.val.right⁻¹ b.val.left := by
        change (a.val⁻¹ * b.val).left = _
        rw [SemidirectProduct.mul_left, inv_left, SemidirectProduct.inv_right, MonoidHom.id_apply]
      rw [hmul, h1, ← map_mul, inv_mul_cancel, map_one]
    have hmem : (a⁻¹ * b).val ∈ H ⊓ autSubgroup G :=
      ⟨(a⁻¹ * b).property, (mem_autSubgroup_iff _).mpr hleft⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have hinv : a⁻¹ * b = 1 := Subtype.ext hmem
    exact inv_mul_eq_one.mp hinv

/-- Monotonicity of surjectivity of `projLeft` under subgroup inclusion. -/
theorem surjective_projLeft_restrict_of_le {H K : Subgroup (Holomorph G)} (hle : H ≤ K)
    (hH : Function.Surjective (fun h : H ↦ projLeft h.val)) :
    Function.Surjective (fun k : K ↦ projLeft k.val) := fun g ↦ by
  obtain ⟨⟨h, hh⟩, rfl⟩ := hH g
  exact ⟨⟨h, hle hh⟩, rfl⟩

end ProjLeft

section FiniteCounting

variable {G : Type*} [Group G] [Finite G]

/-- Orbit-stabilizer counting formula for any subgroup $H \le \mathrm{Hol}(G)$ of a finite group
$G$: $|H| = |\pi_G(H)| \cdot |H \cap \mathrm{Aut}(G)|$. -/
theorem natCard_subgroup_eq_mul_natCard_inf_autSubgroup (H : Subgroup (Holomorph G)) :
    Nat.card H =
      Nat.card (projLeft '' (H : Set (Holomorph G))) * Nat.card ↥(H ⊓ autSubgroup G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Holomorph G) := Fintype.ofFinite (Holomorph G)
  have : Fintype H := Fintype.ofFinite H
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (1 : G)
  rw [Nat.card_eq_fintype_card, ← horb, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    orbit_one_eq_image_projLeft H, natCard_stabilizer_one H]

/-- For a subgroup $H \le \mathrm{Hol}(G)$ of a finite group $G$, the restriction of $\pi_G$ to $H$
is surjective if and only if $|H| = |G| \cdot |H \cap \mathrm{Aut}(G)|$. -/
theorem surjective_projLeft_restrict_iff (H : Subgroup (Holomorph G)) :
    Function.Surjective (fun h : H ↦ projLeft h.val) ↔
      Nat.card H = Nat.card G * Nat.card ↥(H ⊓ autSubgroup G) := by
  have hcount := natCard_subgroup_eq_mul_natCard_inf_autSubgroup H
  have hpos : 0 < Nat.card ↥(H ⊓ autSubgroup G) := Nat.card_pos
  have hsub : (projLeft '' (H : Set (Holomorph G))) ⊆ Set.univ := Set.subset_univ _
  constructor
  · intro hsurj
    have himg : projLeft '' (H : Set (Holomorph G)) = Set.univ := by
      ext g
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨⟨h, hh⟩, rfl⟩ := hsurj g
      exact ⟨h, hh, rfl⟩
    rw [hcount, himg, Nat.card_coe_set_eq, Set.ncard_univ]
  · intro hcard
    have hncard : Nat.card (projLeft '' (H : Set (Holomorph G))) = Nat.card G :=
      Nat.eq_of_mul_eq_mul_right hpos (hcount.symm.trans hcard)
    have hfinite : (Set.univ : Set G).Finite := Set.toFinite Set.univ
    have heq : projLeft '' (H : Set (Holomorph G)) = Set.univ :=
      Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_univ, ← Nat.card_coe_set_eq, hncard]) hfinite
    intro g
    have hg : g ∈ projLeft '' (H : Set (Holomorph G)) := heq.symm ▸ Set.mem_univ g
    rcases hg with ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩

end FiniteCounting

/-! ### 2. Regular subgroups and characterizations -/

section RegularSubgroup

variable {G : Type*} [Group G]

/-- A subgroup $H \le \mathrm{Hol}(G)$ is **regular** if its Cayley-affine action on $G$ is
regular (sharply transitive). -/
def IsRegularSubgroup (H : Subgroup (Holomorph G)) : Prop :=
  MulAction.IsRegular H G

/-- Definitional equality for `Holomorph.IsRegularSubgroup`. -/
theorem isRegularSubgroup_def (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H = MulAction.IsRegular H G := rfl

@[simp, grind =]
theorem isRegularSubgroup_iff (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H ↔ MulAction.IsRegular H G := Iff.rfl

/-- Sharp-transitivity characterization of regular subgroups of `Holomorph G`. -/
theorem isRegularSubgroup_iff_existsUnique_smul (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H ↔ ∀ x y : G, ∃! h : H, h • x = y := by
  rw [isRegularSubgroup_iff, MulAction.isRegular_iff_existsUnique_smul]
  exact and_iff_right ⟨1⟩

/-- A subgroup $H \le \mathrm{Hol}(G)$ is regular if and only if for every $y \in G$ there is a
unique $h \in H$ sending $1$ to $y$. -/
theorem isRegularSubgroup_iff_existsUnique_smul_one_eq (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H ↔ ∀ y : G, ∃! h : H, h • (1 : G) = y := by
  rw [isRegularSubgroup_iff_existsUnique_smul]
  constructor
  · intro h y
    exact h 1 y
  · intro h x y
    obtain ⟨hx, hhx, _⟩ := h x
    obtain ⟨hy, hhy, hyuniq⟩ := h y
    refine ⟨hy * hx⁻¹, ?_, ?_⟩
    · dsimp only
      rw [mul_smul, ← hhx, inv_smul_smul, hhy]
    · intro k hk
      have hk' : (k * hx) • (1 : G) = y := by rw [mul_smul, hhx, hk]
      have heq : k * hx = hy := hyuniq (k * hx) hk'
      exact eq_mul_inv_of_mul_eq heq

/-- Equivalent regularity characterization via unique elements sending any $k \in G$ to $1$:
for every $k \in G$, there exists a unique $h \in H$ such that $h \cdot k = 1$. -/
theorem isRegularSubgroup_iff_existsUnique_smul_eq_one (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H ↔ ∀ k : G, ∃! h : H, h • k = (1 : G) := by
  rw [isRegularSubgroup_iff_existsUnique_smul_one_eq]
  constructor
  · intro h k
    obtain ⟨g, hg, hguniq⟩ := h k
    refine ⟨g⁻¹, ?_, ?_⟩
    · dsimp only
      rw [inv_smul_eq_iff, hg]
    · intro a ha
      have ha' : a⁻¹ • (1 : G) = k := by rw [inv_smul_eq_iff, ha]
      exact inv_injective ((hguniq a⁻¹ ha').trans (inv_inv g).symm)
  · intro h y
    obtain ⟨g, hg, hguniq⟩ := h y
    refine ⟨g⁻¹, ?_, ?_⟩
    · dsimp only
      rw [inv_smul_eq_iff, hg]
    · intro a ha
      have ha' : a⁻¹ • y = (1 : G) := by rw [inv_smul_eq_iff, ha]
      exact inv_injective ((hguniq a⁻¹ ha').trans (inv_inv g).symm)

/-- A subgroup $H \le \mathrm{Hol}(G)$ is regular if and only if the restriction of $\pi_G$ to $H$
is bijective. -/
theorem isRegularSubgroup_iff_bijective_projLeft (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H ↔ Function.Bijective (fun h : H ↦ projLeft h.val) := by
  rw [isRegularSubgroup_iff_existsUnique_smul_one_eq, Function.bijective_iff_existsUnique]
  refine forall_congr' fun y ↦ ?_
  refine existsUnique_congr fun h ↦ ?_
  change h.val • (1 : G) = y ↔ projLeft h.val = y
  rw [projLeft_eq_smul_one]

/-- A subgroup $H \le \mathrm{Hol}(G)$ is regular if and only if $H \cap \mathrm{Aut}(G) = \bot$
and $\pi_G|_H$ is surjective. -/
theorem isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft
    (H : Subgroup (Holomorph G)) :
    IsRegularSubgroup H ↔
      H ⊓ autSubgroup G = ⊥ ∧ Function.Surjective (fun h : H ↦ projLeft h.val) := by
  rw [isRegularSubgroup_iff_bijective_projLeft, Function.Bijective,
    injective_projLeft_restrict_iff]

/-- Characterization (2 + 3 ⇒ regular): a subgroup $H \le \mathrm{Hol}(G)$ with
$H \cap \mathrm{Aut}(G) = \bot$ and surjective $\pi_G|_H$ is regular. -/
theorem isRegularSubgroup_of_inf_autSubgroup_eq_bot_of_surjective_projLeft
    {H : Subgroup (Holomorph G)} (hbot : H ⊓ autSubgroup G = ⊥)
    (hsurj : Function.Surjective (fun h : H ↦ projLeft h.val)) :
    IsRegularSubgroup H :=
  (isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft H).mpr ⟨hbot, hsurj⟩

/-- Every regular subgroup $H \le \mathrm{Hol}(G)$ has the same cardinality as $G$. -/
theorem IsRegularSubgroup.natCard_eq {H : Subgroup (Holomorph G)} (hH : IsRegularSubgroup H) :
    Nat.card H = Nat.card G :=
  MulAction.IsRegular.natCard_eq hH

/-- Every regular subgroup $H \le \mathrm{Hol}(G)$ intersects `autSubgroup G` trivially. -/
theorem IsRegularSubgroup.inf_autSubgroup_eq_bot {H : Subgroup (Holomorph G)}
    (hH : IsRegularSubgroup H) : H ⊓ autSubgroup G = ⊥ :=
  ((isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft H).mp hH).1

/-- For every regular subgroup $H \le \mathrm{Hol}(G)$, `projLeft` restricts to a surjection
$H \twoheadrightarrow G$. -/
theorem IsRegularSubgroup.surjective_projLeft_restrict {H : Subgroup (Holomorph G)}
    (hH : IsRegularSubgroup H) : Function.Surjective (fun h : H ↦ projLeft h.val) :=
  ((isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft H).mp hH).2

/-- Every subgroup $K \le \mathrm{Hol}(G)$ containing a regular subgroup $H$ has surjective
first-coordinate projection. -/
theorem IsRegularSubgroup.surjective_projLeft_of_le {H K : Subgroup (Holomorph G)}
    (hH : IsRegularSubgroup H) (hle : H ≤ K) :
    Function.Surjective (fun k : K ↦ projLeft k.val) :=
  surjective_projLeft_restrict_of_le hle hH.surjective_projLeft_restrict

end RegularSubgroup

section FiniteRegular

variable {G : Type*} [Group G] [Finite G]

/-- Two-out-of-three (1 + 2 ⇒ 3): if $|H| = |G|$ and $H \cap \mathrm{Aut}(G) = \bot$, then
$\pi_G|_H$ is surjective. -/
theorem surjective_projLeft_of_natCard_eq_of_inf_autSubgroup_eq_bot {H : Subgroup (Holomorph G)}
    (hcard : Nat.card H = Nat.card G) (hbot : H ⊓ autSubgroup G = ⊥) :
    Function.Surjective (fun h : H ↦ projLeft h.val) := by
  have hbot1 : Nat.card ↥(⊥ : Subgroup (Holomorph G)) = 1 := Nat.card_unique
  rw [surjective_projLeft_restrict_iff, hbot, hbot1, mul_one]
  exact hcard

/-- Two-out-of-three (1 + 3 ⇒ 2): if $|H| = |G|$ and $\pi_G|_H$ is surjective, then
$H \cap \mathrm{Aut}(G) = \bot$. -/
theorem inf_autSubgroup_eq_bot_of_natCard_eq_of_surjective_projLeft {H : Subgroup (Holomorph G)}
    (hcard : Nat.card H = Nat.card G)
    (hsurj : Function.Surjective (fun h : H ↦ projLeft h.val)) :
    H ⊓ autSubgroup G = ⊥ := by
  have hmul := (surjective_projLeft_restrict_iff H).mp hsurj
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcard1 : Nat.card ↥(H ⊓ autSubgroup G) = 1 :=
    Nat.eq_of_mul_eq_mul_left hpos (by rw [← hmul, hcard, mul_one])
  have : Subsingleton ↥(H ⊓ autSubgroup G) :=
    (Nat.card_eq_one_iff_unique.mp hcard1).1
  rw [eq_bot_iff]
  intro z hz
  exact congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : ↥(H ⊓ autSubgroup G)) 1)

/-- Two-out-of-three (2 + 3 ⇒ 1): if $H \cap \mathrm{Aut}(G) = \bot$ and $\pi_G|_H$ is surjective,
then $|H| = |G|$. -/
theorem natCard_eq_of_inf_autSubgroup_eq_bot_of_surjective_projLeft {H : Subgroup (Holomorph G)}
    (hbot : H ⊓ autSubgroup G = ⊥)
    (hsurj : Function.Surjective (fun h : H ↦ projLeft h.val)) :
    Nat.card H = Nat.card G := by
  have hmul := (surjective_projLeft_restrict_iff H).mp hsurj
  have hbot1 : Nat.card ↥(⊥ : Subgroup (Holomorph G)) = 1 := Nat.card_unique
  rw [hbot, hbot1, mul_one] at hmul
  exact hmul

/-- Finite characterization (1 + 2 ⇒ regular): a subgroup $H \le \mathrm{Hol}(G)$ with $|H| = |G|$
and $H \cap \mathrm{Aut}(G) = \bot$ is regular. -/
theorem isRegularSubgroup_of_natCard_eq_of_inf_autSubgroup_eq_bot {H : Subgroup (Holomorph G)}
    (hcard : Nat.card H = Nat.card G) (hbot : H ⊓ autSubgroup G = ⊥) :
    IsRegularSubgroup H :=
  (isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft H).mpr
    ⟨hbot, surjective_projLeft_of_natCard_eq_of_inf_autSubgroup_eq_bot hcard hbot⟩

/-- Finite characterization (1 + 3 ⇒ regular): a subgroup $H \le \mathrm{Hol}(G)$ with $|H| = |G|$
and surjective $\pi_G|_H$ is regular. -/
theorem isRegularSubgroup_of_natCard_eq_of_surjective_projLeft {H : Subgroup (Holomorph G)}
    (hcard : Nat.card H = Nat.card G)
    (hsurj : Function.Surjective (fun h : H ↦ projLeft h.val)) :
    IsRegularSubgroup H :=
  (isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft H).mpr
    ⟨inf_autSubgroup_eq_bot_of_natCard_eq_of_surjective_projLeft hcard hsurj, hsurj⟩

/-- Pruning criterion: if $K \le \mathrm{Hol}(G)$ contains a regular subgroup, then
$|K| = |G| \cdot |K \cap \mathrm{Aut}(G)|$. -/
theorem natCard_eq_mul_of_le_of_isRegularSubgroup {H K : Subgroup (Holomorph G)}
    (hH : IsRegularSubgroup H) (hle : H ≤ K) :
    Nat.card K = Nat.card G * Nat.card ↥(K ⊓ autSubgroup G) :=
  (surjective_projLeft_restrict_iff K).mp (hH.surjective_projLeft_of_le hle)

end FiniteRegular

/-! ### 3. Lambda-map parametrization of regular subgroups -/

section LambdaParam

variable {G : Type*} [Group G] {H : Subgroup (Holomorph G)}

/-- The bijection $H \simeq G$ induced by the first-coordinate projection $\pi_G|_H$ for a regular
subgroup $H \le \mathrm{Hol}(G)$. -/
noncomputable def IsRegularSubgroup.projLeftEquiv (hH : IsRegularSubgroup H) : H ≃ G :=
  Equiv.ofBijective (fun h : H ↦ projLeft h.val)
    ((isRegularSubgroup_iff_bijective_projLeft H).mp hH)

/-- Definitional equality for `IsRegularSubgroup.projLeftEquiv`. -/
theorem IsRegularSubgroup.projLeftEquiv_def (hH : IsRegularSubgroup H) :
    hH.projLeftEquiv = Equiv.ofBijective (fun h : H ↦ projLeft h.val)
      ((isRegularSubgroup_iff_bijective_projLeft H).mp hH) := rfl

@[simp, grind =]
theorem IsRegularSubgroup.projLeftEquiv_apply (hH : IsRegularSubgroup H) (h : H) :
    hH.projLeftEquiv h = h.val.left := rfl

@[simp, grind =]
theorem IsRegularSubgroup.projLeftEquiv_symm_left (hH : IsRegularSubgroup H) (g : G) :
    (hH.projLeftEquiv.symm g).val.left = g :=
  hH.projLeftEquiv.apply_symm_apply g

/-- The unique automorphism $\lambda_g \in \mathrm{Aut}(G)$ associated to $g \in G$ by a regular
subgroup $H = \{(g, \lambda_g) \mid g \in G\} \le \mathrm{Hol}(G)$. -/
noncomputable def IsRegularSubgroup.lambda (hH : IsRegularSubgroup H) (g : G) : MulAut G :=
  (hH.projLeftEquiv.symm g).val.right

/-- Definitional equality for `IsRegularSubgroup.lambda`. -/
theorem IsRegularSubgroup.lambda_def (hH : IsRegularSubgroup H) (g : G) :
    hH.lambda g = (hH.projLeftEquiv.symm g).val.right := rfl

/-- The unique element of $H$ with left coordinate $g$ is $(g, \lambda_g)$. -/
theorem IsRegularSubgroup.coe_projLeftEquiv_symm (hH : IsRegularSubgroup H) (g : G) :
    (hH.projLeftEquiv.symm g : Holomorph G) = SemidirectProduct.mk g (hH.lambda g) :=
  SemidirectProduct.ext (hH.projLeftEquiv_symm_left g) rfl

/-- For every $g \in G$, the element $(g, \lambda_g)$ belongs to the regular subgroup $H$. -/
theorem IsRegularSubgroup.mk_lambda_mem (hH : IsRegularSubgroup H) (g : G) :
    (SemidirectProduct.mk g (hH.lambda g) : Holomorph G) ∈ H := by
  rw [← hH.coe_projLeftEquiv_symm g]
  exact (hH.projLeftEquiv.symm g).property

/-- For every $z \in H$, its automorphism component equals `hH.lambda z.left`. -/
theorem IsRegularSubgroup.lambda_eq_right_of_mem (hH : IsRegularSubgroup H) {z : Holomorph G}
    (hz : z ∈ H) : hH.lambda z.left = z.right := by
  have heq : hH.projLeftEquiv.symm z.left = ⟨z, hz⟩ :=
    hH.projLeftEquiv.injective (by simp)
  simpa [lambda_def] using congrArg (fun h : H ↦ h.val.right) heq

/-- Graph characterization of a regular subgroup: $z \in H$ if and only if
$z = (z.\mathrm{left}, \lambda_{z.\mathrm{left}})$. -/
theorem IsRegularSubgroup.mem_iff_eq_mk_lambda (hH : IsRegularSubgroup H) (z : Holomorph G) :
    z ∈ H ↔ z = SemidirectProduct.mk z.left (hH.lambda z.left) := by
  constructor
  · intro hz
    exact SemidirectProduct.ext rfl (hH.lambda_eq_right_of_mem hz).symm
  · intro hz
    rw [hz]
    exact hH.mk_lambda_mem z.left

/-- At the identity $1 \in G$, $\lambda_1 = \mathrm{id}_G$. -/
@[simp, grind =]
theorem IsRegularSubgroup.lambda_one (hH : IsRegularSubgroup H) : hH.lambda 1 = 1 :=
  hH.lambda_eq_right_of_mem H.one_mem

/-- Multiplicative composition law for the $\lambda$-map of a regular subgroup:
$\lambda_{g \cdot \lambda_g(k)} = \lambda_g \circ \lambda_k$. -/
theorem IsRegularSubgroup.lambda_mul_apply (hH : IsRegularSubgroup H) (g k : G) :
    hH.lambda (g * hH.lambda g k) = hH.lambda g * hH.lambda k := by
  have hmul :
      (SemidirectProduct.mk g (hH.lambda g) : Holomorph G) *
        SemidirectProduct.mk k (hH.lambda k) ∈ H :=
    H.mul_mem (hH.mk_lambda_mem g) (hH.mk_lambda_mem k)
  simpa [SemidirectProduct.mul_left, SemidirectProduct.mul_right] using
    hH.lambda_eq_right_of_mem hmul

/-- Inversion formula for the $\lambda$-map of a regular subgroup:
$\lambda_g^{-1} = \lambda_{\lambda_g^{-1}(g^{-1})}$. -/
theorem IsRegularSubgroup.lambda_inv (hH : IsRegularSubgroup H) (g : G) :
    (hH.lambda g)⁻¹ = hH.lambda ((hH.lambda g)⁻¹ g⁻¹) := by
  have hcomp := hH.lambda_mul_apply g ((hH.lambda g)⁻¹ g⁻¹)
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, mul_inv_cancel, hH.lambda_one] at hcomp
  exact (eq_inv_of_mul_eq_one_right hcomp.symm).symm

end LambdaParam

/-! ### 4. Conjugation of regular subgroups in `Holomorph G` and `Aut(G)` -/

section Conjugation

variable {G : Type*} [Group G] {H H₁ H₂ : Subgroup (Holomorph G)}

/-- Conjugating a regular subgroup $H \le \mathrm{Hol}(G)$ by any element
$(1, \beta) \in A(G)$ yields a regular subgroup of $\mathrm{Hol}(G)$. -/
theorem IsRegularSubgroup.conj_inr (hH : IsRegularSubgroup H) (β : MulAut G) :
    IsRegularSubgroup
      (H.map (MulAut.conj (SemidirectProduct.inr β : Holomorph G)).toMonoidHom) := by
  rw [isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_inf, Subgroup.mem_map, mem_autSubgroup_iff] at hz
    rcases hz with ⟨⟨w, hw, rfl⟩, hleft⟩
    have hwleft : β w.left = 1 := by
      simpa [MulAut.conj_apply, mul_left, inv_left] using hleft
    have hw1 : w.left = 1 := β.injective (hwleft.trans (map_one β).symm)
    have hwbot : w ∈ H ⊓ autSubgroup G := ⟨hw, (mem_autSubgroup_iff w).mpr hw1⟩
    rw [hH.inf_autSubgroup_eq_bot, Subgroup.mem_bot] at hwbot
    simp [hwbot]
  · intro g
    let w : Holomorph G := SemidirectProduct.mk (β⁻¹ g) (hH.lambda (β⁻¹ g))
    have hw : w ∈ H := hH.mk_lambda_mem (β⁻¹ g)
    refine ⟨⟨MulAut.conj (SemidirectProduct.inr β : Holomorph G) w, ⟨w, hw, rfl⟩⟩, ?_⟩
    change (SemidirectProduct.inr β * w * (SemidirectProduct.inr β)⁻¹ : Holomorph G).left = g
    simp [w]

/-- Every $\mathrm{Hol}(G)$-conjugate of a regular subgroup $H \le \mathrm{Hol}(G)$ coincides with
an $\mathrm{Aut}(G)$-conjugate of $H$. -/
theorem IsRegularSubgroup.exists_aut_conj_eq (hH : IsRegularSubgroup H) (z : Holomorph G) :
    ∃ β : MulAut G,
      H.map (MulAut.conj z).toMonoidHom =
        H.map (MulAut.conj (SemidirectProduct.inr β : Holomorph G)).toMonoidHom := by
  let k : G := z.right⁻¹ z.left⁻¹
  let h : Holomorph G := SemidirectProduct.mk k (hH.lambda k)
  have hh : h ∈ H := hH.mk_lambda_mem k
  have hH_self : H.map (MulAut.conj h).toMonoidHom = H := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact H.mul_mem (H.mul_mem hh hw) (H.inv_mem hh)
    · intro hx
      exact ⟨h⁻¹ * x * h, H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh, by simp [mul_assoc]⟩
  have hleft : (z * h).left = 1 := by
    change z.left * z.right (z.right⁻¹ z.left⁻¹) = 1
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, mul_inv_cancel]
  let β : MulAut G := (z * h).right
  have hzh : z * h = SemidirectProduct.inr β := SemidirectProduct.ext hleft rfl
  refine ⟨β, ?_⟩
  have hcomp :
      (MulAut.conj z).toMonoidHom.comp (MulAut.conj h).toMonoidHom =
        (MulAut.conj (z * h)).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    simp [MulAut.conj_apply, mul_assoc]
  calc
    H.map (MulAut.conj z).toMonoidHom
        = (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj z).toMonoidHom := by rw [hH_self]
    _ = H.map ((MulAut.conj z).toMonoidHom.comp (MulAut.conj h).toMonoidHom) :=
          Subgroup.map_map _ _ _
    _ = H.map (MulAut.conj (z * h)).toMonoidHom := by rw [hcomp]
    _ = H.map (MulAut.conj (SemidirectProduct.inr β : Holomorph G)).toMonoidHom := by rw [hzh]

/-- Every $\mathrm{Hol}(G)$-conjugate of a regular subgroup $H \le \mathrm{Hol}(G)$ is again a
regular subgroup of $\mathrm{Hol}(G)$. -/
theorem IsRegularSubgroup.conj (hH : IsRegularSubgroup H) (z : Holomorph G) :
    IsRegularSubgroup (H.map (MulAut.conj z).toMonoidHom) := by
  obtain ⟨β, hβ⟩ := hH.exists_aut_conj_eq z
  rw [hβ]
  exact hH.conj_inr β

/-- Two regular subgroups of $\mathrm{Hol}(G)$ are conjugate in $\mathrm{Hol}(G)$ if and only if
they are conjugate by an element of $\mathrm{Aut}(G)$. -/
theorem IsRegularSubgroup.exists_holomorph_conj_iff_exists_aut_conj (h₁ : IsRegularSubgroup H₁) :
    (∃ z : Holomorph G, H₁.map (MulAut.conj z).toMonoidHom = H₂) ↔
      ∃ β : MulAut G, H₁.map (MulAut.conj (SemidirectProduct.inr β : Holomorph G)).toMonoidHom =
        H₂ := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨β, hβ⟩ := h₁.exists_aut_conj_eq z
    exact ⟨β, hβ.symm⟩
  · rintro ⟨β, hβ⟩
    exact ⟨SemidirectProduct.inr β, hβ⟩

/-- Formula for the $\lambda$-map of the $\mathrm{Aut}(G)$-conjugate $(1, \beta) H (1, \beta)^{-1}$:
$\lambda'_k = \beta \circ \lambda_{\beta^{-1}(k)} \circ \beta^{-1}$. -/
theorem IsRegularSubgroup.conj_inr_lambda (hH : IsRegularSubgroup H) (β : MulAut G) (k : G) :
    (hH.conj_inr β).lambda k = β * hH.lambda (β⁻¹ k) * β⁻¹ := by
  have hmem :
      (SemidirectProduct.inr β : Holomorph G) *
        SemidirectProduct.mk (β⁻¹ k) (hH.lambda (β⁻¹ k)) *
        (SemidirectProduct.inr β : Holomorph G)⁻¹ ∈
        H.map (MulAut.conj (SemidirectProduct.inr β : Holomorph G)).toMonoidHom :=
    ⟨SemidirectProduct.mk (β⁻¹ k) (hH.lambda (β⁻¹ k)), hH.mk_lambda_mem (β⁻¹ k), rfl⟩
  have hval := (hH.conj_inr β).lambda_eq_right_of_mem hmem
  simpa [mul_left, inv_left, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
    MulEquiv.apply_symm_apply] using hval

end Conjugation

/-! ### 5. Sylow $p$-subgroup reduction for finite $p$-groups -/

section SylowReduction

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- If $G$ is a finite $p$-group, then every regular subgroup $H \le \mathrm{Hol}(G)$ is a
$p$-group. -/
theorem IsRegularSubgroup.isPGroup {H : Subgroup (Holomorph G)} (hH : IsRegularSubgroup H)
    (hG : IsPGroup p G) : IsPGroup p H := by
  rw [IsPGroup.iff_card] at hG ⊢
  rcases hG with ⟨n, hn⟩
  exact ⟨n, hH.natCard_eq.trans hn⟩

/-- If $G$ is a finite $p$-group and $P$ is a fixed Sylow $p$-subgroup of $\mathrm{Hol}(G)$, then
every regular subgroup $H \le \mathrm{Hol}(G)$ is $\mathrm{Hol}(G)$-conjugate to a regular subgroup
contained in $P$. -/
theorem IsRegularSubgroup.exists_conj_le_sylow {H : Subgroup (Holomorph G)}
    (hH : IsRegularSubgroup H) (hG : IsPGroup p G) (P : Sylow p (Holomorph G)) :
    ∃ z : Holomorph G, H.map (MulAut.conj z).toMonoidHom ≤ P := by
  obtain ⟨Q, hHQ⟩ := (hH.isPGroup hG).exists_le_sylow
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq (Holomorph G) Q P
  refine ⟨z, ?_⟩
  rw [← hz]
  intro x hx
  rcases hx with ⟨w, hw, rfl⟩
  exact ⟨w, hHQ hw, rfl⟩

/-- If $G$ is a finite $p$-group and $P$ is a fixed Sylow $p$-subgroup of $\mathrm{Hol}(G)$, then
every regular subgroup $H \le \mathrm{Hol}(G)$ is $\mathrm{Aut}(G)$-conjugate to a regular subgroup
contained in $P$. -/
theorem IsRegularSubgroup.exists_aut_conj_le_sylow {H : Subgroup (Holomorph G)}
    (hH : IsRegularSubgroup H) (hG : IsPGroup p G) (P : Sylow p (Holomorph G)) :
    ∃ β : MulAut G,
      H.map (MulAut.conj (SemidirectProduct.inr β : Holomorph G)).toMonoidHom ≤ P := by
  obtain ⟨z, hz⟩ := hH.exists_conj_le_sylow hG P
  obtain ⟨β, hβ⟩ := hH.exists_aut_conj_eq z
  exact ⟨β, hβ ▸ hz⟩

end SylowReduction

/-! ### 6. Canonical regular and non-regular witnesses -/

section Witnesses

/-- The left-translation subgroup `translationSubgroup G` is always a regular subgroup of
`Holomorph G`. -/
theorem isRegularSubgroup_translationSubgroup (G : Type*) [Group G] :
    IsRegularSubgroup (translationSubgroup G) := by
  rw [isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
  refine ⟨?_, fun g ↦
    ⟨⟨SemidirectProduct.inl g, (mem_translationSubgroup_iff _).mpr rfl⟩, rfl⟩⟩
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_inf, mem_translationSubgroup_iff, mem_autSubgroup_iff] at hz
  exact SemidirectProduct.ext hz.2 hz.1

/-- The $\lambda$-map of `translationSubgroup G` is identically $1$. -/
@[simp, grind =]
theorem lambda_translationSubgroup (G : Type*) [Group G] (g : G) :
    (isRegularSubgroup_translationSubgroup G).lambda g = 1 :=
  (isRegularSubgroup_translationSubgroup G).lambda_eq_right_of_mem
    ((mem_translationSubgroup_iff (SemidirectProduct.inl g : Holomorph G)).mpr rfl)

/-- The opposing right-regular subgroup `(rightRegHom G).range` is always a regular subgroup of
`Holomorph G`. -/
theorem isRegularSubgroup_range_rightRegHom (G : Type*) [Group G] :
    IsRegularSubgroup (rightRegHom G).range := by
  rw [isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
  refine ⟨?_, fun g ↦ ⟨⟨rightRegHom G g⁻¹, ⟨g⁻¹, rfl⟩⟩, by simp [projLeft_def]⟩⟩
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_inf, MonoidHom.mem_range, mem_autSubgroup_iff] at hz
  rcases hz with ⟨⟨g, rfl⟩, hg⟩
  rw [rightRegHom_left] at hg
  have hg1 : g = 1 := inv_eq_one.mp hg
  simp [hg1]

/-- For the nontrivial cyclic group `Multiplicative (ZMod 3)`, the automorphism subgroup
`autSubgroup` is not a regular subgroup of `Holomorph (Multiplicative (ZMod 3))`. -/
theorem not_isRegularSubgroup_autSubgroup_zmod_three :
    ¬ IsRegularSubgroup (autSubgroup (Multiplicative (ZMod 3))) := by
  intro hreg
  have hsurj := hreg.surjective_projLeft_restrict
  obtain ⟨⟨z, hz⟩, h1⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 3))
  have hz1 : z.left = 1 := (mem_autSubgroup_iff z).mp hz
  dsimp only at h1
  rw [projLeft_def, hz1] at h1
  exact zero_ne_one (congrArg Multiplicative.toAdd h1)

end Witnesses

end Holomorph

end
