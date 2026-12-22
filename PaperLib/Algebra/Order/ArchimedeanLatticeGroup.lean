module

public import PaperLib.Algebra.Order.ConvexLatticeSubgroup
public import PaperLib.Algebra.Order.DimensionGroup
public import PaperLib.Algebra.Order.OrderedGroup

/-!
# Maximal $\ell$-Ideals, Archimedean $\ell$-Groups, Iwasawa's Theorem, and Divisible Hulls

Maximal $\ell$-ideals (`AddSubgroup.IsMaximalLatticeIdeal`), Archimedean $\ell$-groups
(`IsArchimedeanLatticeGroup`), the Iwasawa–Birkhoff commutativity theorem, Hölder–Dedekind real
characters, and rational divisible hulls (`LatticeDivisibleHull A`) of commutative $\ell$-groups.

## Main declarations
- `AddSubgroup.IsMaximalLatticeIdeal`, `Order.isStrongOrderUnit_iff_isOrderUnit`,
  `IsArchimedeanLatticeGroup`, `isArchimedeanLatticeGroup_iff_archimedean`,
  `IsArchimedeanLatticeGroup.add_comm`,
  `AddSubgroup.isMaximalLatticeIdeal_iff_exists_latticeAddMonoidHom_real`,
  `LatticeDivisibleHull`, `LatticeDivisibleHull.existsUnique_latticeAddMonoidHom`.
-/

@[expose] public section

section MaximalLatticeIdeals
namespace AddSubgroup
/-- An $\ell$-ideal `M` of a lattice-ordered additive group `G` is a *maximal $\ell$-ideal* if
`M ≠ ⊤` and every $\ell$-ideal containing `M` equals either `M` or `⊤`. -/
class IsMaximalLatticeIdeal (G : Type*) [AddGroup G] [Lattice G] (M : AddSubgroup G) : Prop
    extends IsLatticeIdeal G M where
  /-- Properness `M ≠ ⊤`. -/
  ne_top : M ≠ ⊤
  /-- Maximality among proper $\ell$-ideals. -/
  eq_or_eq_top : ∀ ⦃J : AddSubgroup G⦄ [IsLatticeIdeal G J], M ≤ J → J = M ∨ J = ⊤

/-- Unfolding characterization of `AddSubgroup.IsMaximalLatticeIdeal`. -/
@[simp, grind =] theorem isMaximalLatticeIdeal_iff {G : Type*} [AddGroup G] [Lattice G]
    {M : AddSubgroup G} : IsMaximalLatticeIdeal G M ↔ IsLatticeIdeal G M ∧ M ≠ ⊤ ∧
      ∀ ⦃J : AddSubgroup G⦄ [IsLatticeIdeal G J], M ≤ J → J = M ∨ J = ⊤ :=
  ⟨fun h ↦ ⟨h.toIsLatticeIdeal, h.ne_top, fun _ _ hMJ ↦ h.eq_or_eq_top hMJ⟩,
   fun ⟨hI, hne, hm⟩ ↦ { toIsLatticeIdeal := hI, ne_top := hne, eq_or_eq_top := hm }⟩

/-- The improper subgroup `⊤` is never a maximal $\ell$-ideal. -/
theorem not_isMaximalLatticeIdeal_top (G : Type*) [AddGroup G] [Lattice G] :
    ¬ IsMaximalLatticeIdeal G (⊤ : AddSubgroup G) := fun h ↦ h.ne_top rfl

/-- On `ℤ`, the trivial subgroup `⊥` is a maximal $\ell$-ideal. -/
theorem isMaximalLatticeIdeal_bot_int : IsMaximalLatticeIdeal ℤ (⊥ : AddSubgroup ℤ) where
  ne_top h := by have h1 : (1 : ℤ) ∈ (⊤ : AddSubgroup ℤ) := trivial; rw [← h, mem_bot] at h1; omega
  eq_or_eq_top J _ _ := by
    by_cases h0 : ∀ x : ℤ, x ∈ J → x = 0
    · exact Or.inl (le_antisymm (fun x hx ↦ mem_bot.mpr (h0 x hx)) bot_le)
    · right; push Not at h0; obtain ⟨x, hxJ, hx0⟩ := h0
      have h1J : (1 : ℤ) ∈ J := IsConvexLatticeSubgroup.mem_of_nonneg_of_le (by decide)
        (Int.one_le_abs hx0) (IsConvexLatticeSubgroup.abs_mem hxJ)
      exact eq_top_iff.mpr fun z _ ↦ by simpa using J.zsmul_mem h1J z

/-- On `ℤ × ℤ`, `⊥` is an $\ell$-ideal that is not maximal (properly contained in `ker fst`). -/
theorem not_isMaximalLatticeIdeal_bot_int_prod :
    ¬ IsMaximalLatticeIdeal (ℤ × ℤ) (⊥ : AddSubgroup (ℤ × ℤ)) := fun h ↦ by
  let K := (LatticeAddMonoidHom.fst ℤ ℤ : ℤ × ℤ →+ ℤ).ker
  rcases h.eq_or_eq_top (J := K) bot_le with hbot | htop
  · have hmem : ((0, 1) : ℤ × ℤ) ∈ K := rfl; rw [hbot, mem_bot] at hmem; revert hmem; decide
  · exact isPrimeLatticeIdeal_ker_fst_int.ne_top htop

section CommutativeMaximal
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

namespace IsMaximalLatticeIdeal

/-- Every maximal $\ell$-ideal `M` of a commutative $\ell$-group `A` is a prime $\ell$-ideal. -/
instance toIsPrimeLatticeIdeal (M : AddSubgroup A)
    [hM : IsMaximalLatticeIdeal A M] : IsPrimeLatticeIdeal A M := by
  have hex : ∃ g : A, g ∉ M := by by_contra! hall; exact hM.ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨g, hgM⟩ := hex; obtain ⟨P, hP, hMP, _⟩ := exists_isPrimeLatticeIdeal_notMem hgM
  let _ : IsLatticeIdeal A P := hP.toIsLatticeIdeal
  exact (hM.eq_or_eq_top hMP).elim (fun h ↦ h ▸ hP) fun htop ↦ False.elim (hP.ne_top htop)

end IsMaximalLatticeIdeal

/-- An $\ell$-ideal `I` avoiding strong unit `u` extends to a maximal $\ell$-ideal avoiding `u`. -/
theorem exists_isMaximalLatticeIdeal_notMem_of_isStrongOrderUnit {u : A}
    (hu : Order.IsStrongOrderUnit u) {I : AddSubgroup A} [IsLatticeIdeal A I] (huI : u ∉ I) :
    ∃ M : AddSubgroup A, IsMaximalLatticeIdeal A M ∧ I ≤ M ∧ u ∉ M := by
  obtain ⟨M, hMmax⟩ := exists_maximal_isLatticeIdeal_notMem huI
  obtain ⟨hMideal, hIM, huM⟩ := hMmax.prop; let _ : IsLatticeIdeal A M := hMideal
  refine ⟨M, { ne_top := fun htop ↦ huM (htop ▸ trivial), eq_or_eq_top := fun {J} _ hMJ ↦ ?_ },
    hIM, huM⟩
  by_cases huJ : u ∈ J
  · exact Or.inr (eq_top_iff.mpr ((Order.isStrongOrderUnit_iff_principalLatticeIdeal_eq_top.mp hu).2
      ▸ principalLatticeIdeal_le_iff.mpr huJ))
  · exact Or.inl (le_antisymm (hMmax.le_of_ge ⟨inferInstance, hIM.trans hMJ, huJ⟩ hMJ) hMJ)

/-- Any proper $\ell$-ideal `I ≠ ⊤` extends to a maximal $\ell$-ideal avoiding strong unit `u`. -/
theorem exists_isMaximalLatticeIdeal_of_isStrongOrderUnit_of_ne_top {u : A}
    (hu : Order.IsStrongOrderUnit u) {I : AddSubgroup A} [IsLatticeIdeal A I] (hI : I ≠ ⊤) :
    ∃ M : AddSubgroup A, IsMaximalLatticeIdeal A M ∧ I ≤ M ∧ u ∉ M :=
  exists_isMaximalLatticeIdeal_notMem_of_isStrongOrderUnit hu fun huI ↦ hI <| eq_top_iff.mpr
    ((Order.isStrongOrderUnit_iff_principalLatticeIdeal_eq_top.mp hu).2 ▸
      principalLatticeIdeal_le_iff.mpr huI)

/-- Every nontrivial commutative $\ell$-group with strong unit `u` has a maximal $\ell$-ideal. -/
theorem exists_isMaximalLatticeIdeal_of_isStrongOrderUnit [Nontrivial A] {u : A}
    (hu : Order.IsStrongOrderUnit u) :
    ∃ M : AddSubgroup A, IsMaximalLatticeIdeal A M ∧ u ∉ M := by
  have hbot : (⊥ : AddSubgroup A) ≠ ⊤ := fun h ↦
    let ⟨x, hx⟩ := exists_ne (0 : A); hx (mem_bot.mp (h ▸ (trivial : x ∈ (⊤ : AddSubgroup A))))
  obtain ⟨M, hM, _, huM⟩ := exists_isMaximalLatticeIdeal_of_isStrongOrderUnit_of_ne_top hu hbot
  exact ⟨M, hM, huM⟩
end CommutativeMaximal
end AddSubgroup
end MaximalLatticeIdeals

/-- On a lattice-ordered abelian group, `Order.IsStrongOrderUnit` and `Order.IsOrderUnit`
coincide. -/
theorem Order.isStrongOrderUnit_iff_isOrderUnit {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} : Order.IsStrongOrderUnit u ↔ Order.IsOrderUnit u :=
  Order.isStrongOrderUnit_iff_neg_nsmul_le_and_le.trans Order.isOrderUnit_iff.symm

section ArchimedeanLatticeGroups
/-- `G` is an *Archimedean $\ell$-group* if `0 ≤ x, y` and `∀ n : ℕ, n • x ≤ y` imply `x = 0`. -/
class IsArchimedeanLatticeGroup (G : Type*) [AddMonoid G] [LE G] : Prop where
  /-- Infinitesimal nonnegative elements vanish. -/
  eq_zero_of_forall_nsmul_le : ∀ ⦃x y : G⦄, 0 ≤ x → 0 ≤ y → (∀ n : ℕ, n • x ≤ y) → x = 0

/-- Unfolding characterization of `IsArchimedeanLatticeGroup`. -/
@[simp, grind =] theorem isArchimedeanLatticeGroup_iff {G : Type*} [AddMonoid G] [LE G] :
    IsArchimedeanLatticeGroup G ↔
      ∀ ⦃x y : G⦄, 0 ≤ x → 0 ≤ y → (∀ n : ℕ, n • x ≤ y) → x = 0 :=
  ⟨fun h ↦ h.eq_zero_of_forall_nsmul_le, fun h ↦ ⟨h⟩⟩

/-- Any `IsArchimedeanAddGroup` partially ordered additive group with left-monotone addition
satisfies `IsArchimedeanLatticeGroup`. -/
theorem isArchimedeanLatticeGroup_of_isArchimedeanAddGroup (G : Type*) [AddGroup G]
    [PartialOrder G] [AddLeftMono G] [IsArchimedeanAddGroup G] :
    IsArchimedeanLatticeGroup G where
  eq_zero_of_forall_nsmul_le x y hx _ hbound := by
    by_contra hx0
    have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    obtain ⟨n, hn⟩ := IsArchimedeanAddGroup.arch y hpos
    exact (hn.trans_lt (by simpa [succ_nsmul] using add_lt_add_right hpos (n • x))).not_ge
      (hbound (n + 1))

/-- Any `Archimedean` partially ordered abelian group satisfies `IsArchimedeanLatticeGroup`. -/
theorem isArchimedeanLatticeGroup_of_archimedean (G : Type*) [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [Archimedean G] : IsArchimedeanLatticeGroup G :=
  isArchimedeanLatticeGroup_of_isArchimedeanAddGroup G

/-- On a linearly ordered abelian group, `IsArchimedeanLatticeGroup G ↔ Archimedean G`. -/
theorem isArchimedeanLatticeGroup_iff_archimedean {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : IsArchimedeanLatticeGroup G ↔ Archimedean G := by
  refine ⟨fun h ↦ ⟨fun x {y} hy ↦ ?_⟩, fun _ ↦ isArchimedeanLatticeGroup_of_archimedean G⟩
  by_contra! hall
  exact hy.ne' (h.eq_zero_of_forall_nsmul_le hy.le (le_sup_right : 0 ≤ x ⊔ 0)
    fun n ↦ (hall n).le.trans le_sup_left)

namespace Prod

/-- Binary direct products preserve `IsArchimedeanLatticeGroup`. -/
instance instIsArchimedeanLatticeGroup {G H : Type*} [AddMonoid G] [LE G]
    [IsArchimedeanLatticeGroup G] [AddMonoid H] [LE H] [IsArchimedeanLatticeGroup H] :
    IsArchimedeanLatticeGroup (G × H) := ⟨fun _ _ hx hy hb ↦ Prod.ext
  (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx.1 hy.1 fun n ↦ (hb n).1)
  (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx.2 hy.2 fun n ↦ (hb n).2)⟩

end Prod

namespace Pi

/-- Arbitrary indexed direct products preserve `IsArchimedeanLatticeGroup`. -/
instance instIsArchimedeanLatticeGroup {ι : Type*} {G : ι → Type*} [∀ i, AddMonoid (G i)]
    [∀ i, LE (G i)] [∀ i, IsArchimedeanLatticeGroup (G i)] : IsArchimedeanLatticeGroup (∀ i, G i) :=
  ⟨fun _ _ hx hy hb ↦ funext fun i ↦
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hx i) (hy i) fun n ↦ hb n i⟩

end Pi

namespace AddSubgroup

/-- Bounded product $\ell$-groups `AddSubgroup.boundedPi u` are Archimedean. -/
instance instIsArchimedeanLatticeGroupBoundedPi {ι : Type*} {G : ι → Type*}
    [∀ i, AddGroup (G i)] [∀ i, Lattice (G i)] [∀ i, AddLeftMono (G i)] [∀ i, AddRightMono (G i)]
    [∀ i, IsArchimedeanLatticeGroup (G i)] (u : ∀ i, G i) :
    IsArchimedeanLatticeGroup (AddSubgroup.boundedPi u) where
  eq_zero_of_forall_nsmul_le _ _ hx hy hbound := Subtype.ext <| funext fun i ↦
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hx i) (hy i) fun n ↦ hbound n i

end AddSubgroup

/-- `ℤ` is an Archimedean $\ell$-group. -/
instance instIsArchimedeanLatticeGroupInt : IsArchimedeanLatticeGroup ℤ :=
  isArchimedeanLatticeGroup_of_archimedean ℤ

/-- `ℝ` is an Archimedean $\ell$-group. -/
instance instIsArchimedeanLatticeGroupReal : IsArchimedeanLatticeGroup ℝ :=
  isArchimedeanLatticeGroup_of_archimedean ℝ

/-- Positive witness: `ℤ × ℤ` is an Archimedean $\ell$-group. -/
theorem isArchimedeanLatticeGroup_int_prod_int : IsArchimedeanLatticeGroup (ℤ × ℤ) := inferInstance

/-- Separation from `Archimedean`: `ℤ × ℤ` is `IsArchimedeanLatticeGroup` yet NOT `Archimedean`. -/
theorem not_archimedean_int_prod_int : ¬ Archimedean (ℤ × ℤ) := fun h ↦ by
  have hy : ((0, 0) : ℤ × ℤ) < (1, 0) := lt_of_le_of_ne ⟨by decide, by decide⟩ (by decide)
  obtain ⟨n, hn⟩ := @Archimedean.arch (ℤ × ℤ) _ _ h (0, 1) (1, 0) hy
  have hn2 : (1 : ℤ) ≤ (n • ((1, 0) : ℤ × ℤ)).2 := hn.2; simp at hn2

/-- Negative witness: `LexLatticeProd ℤ ℤ` is not `IsArchimedeanLatticeGroup`. -/
theorem LexLatticeProd.not_isArchimedeanLatticeGroup_int :
    ¬ IsArchimedeanLatticeGroup (LexLatticeProd ℤ ℤ) := fun h ↦ by
  let x : LexLatticeProd ℤ ℤ := ⟨0, 1⟩; let y : LexLatticeProd ℤ ℤ := ⟨1, 0⟩
  have hx : 0 ≤ x := LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, by decide⟩)
  have hy : 0 ≤ y := LexLatticeProd.le_iff.mpr (Or.inl (by decide))
  have h0 : x = 0 := h.eq_zero_of_forall_nsmul_le hx hy
    fun n ↦ LexLatticeProd.le_iff.mpr (Or.inl (by simp [x, y]))
  have h10 : (1 : ℤ) = 0 := congrArg LexLatticeProd.snd h0; omega
end ArchimedeanLatticeGroups
section IwasawaCommutativity
variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
/-- **Disjoint-Conjugate Bound**: in any additive $\ell$-group `G`, if `0 ≤ g` and
`x ⊓ (-g + x + g) = 0`, then `n • x ≤ g` for every `n : ℕ`. -/
theorem nsmul_le_of_inf_conj_eq_zero {x g : G} (hg : 0 ≤ g)
    (hdisj : x ⊓ (-g + x + g) = 0) (n : ℕ) : n • x ≤ g := by
  suffices h : -g + n • x ≤ 0 by simpa using add_le_add_right h g
  induction n with
  | zero => simpa using neg_nonpos.mpr hg
  | succ k ih =>
    have h1 : -g + (k + 1) • x ≤ x := by
      rw [succ_nsmul, ← add_assoc]; exact (add_le_add_left ih x).trans (zero_add x).le
    have h2 : -g + (k + 1) • x ≤ -g + x + g := by
      rw [succ_nsmul', ← add_assoc]
      exact (show -g + x + k • x = (-g + x + g) + (-g + k • x) by simp [add_assoc]) ▸
        (add_le_add_right ih _).trans_eq (add_zero _)
    exact (le_inf h1 h2).trans hdisj.le

/-- Orthogonality `x ⊓ y = 0` (`0 ≤ x, y`) is preserved under `-g + · + g` (`0 ≤ g`). -/
theorem IsArchimedeanLatticeGroup.orth_conj_neg_add_nonneg [IsArchimedeanLatticeGroup G]
    {x y g : G} (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 0 ≤ g) (hxy : x ⊓ y = 0) :
    (-g + x + g) ⊓ y = 0 := by
  set w := (-g + x + g) ⊓ y
  have hw0 : 0 ≤ w := le_inf (by simpa using map_nonneg (OrderAddMonoidIso.conj (-g)) hx) hy
  set v := g + w + -g with hv_def
  have hv0 : 0 ≤ v := by simpa [hv_def] using map_nonneg (OrderAddMonoidIso.conj g) hw0
  have hvw : -g + v + g = w := by simp [hv_def, add_assoc]
  have hvx : v ≤ x := (add_le_add_left (add_le_add_right inf_le_left g) (-g)).trans_eq
    (by simp [add_assoc])
  have hv_orth : v ⊓ (-g + v + g) = 0 := by
    rw [hvw]; exact le_antisymm ((inf_le_inf hvx inf_le_right).trans hxy.le) (le_inf hv0 hw0)
  rw [← hvw, eq_zero_of_forall_nsmul_le hv0 hg (nsmul_le_of_inf_conj_eq_zero hg hv_orth),
    add_zero, neg_add_cancel]

/-- Orthogonality `x ⊓ y = 0` (`0 ≤ x, y`) is preserved under `g + · + -g` (`0 ≤ g`). -/
theorem IsArchimedeanLatticeGroup.orth_conj_add_neg_nonneg [IsArchimedeanLatticeGroup G]
    {x y g : G} (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 0 ≤ g) (hxy : x ⊓ y = 0) :
    (g + x + -g) ⊓ y = 0 := by
  set w := (g + x + -g) ⊓ y
  have hw0 : 0 ≤ w := le_inf (by simpa using map_nonneg (OrderAddMonoidIso.conj g) hx) hy
  have h1 : -g + w + g ≤ x :=
    (add_le_add_left (add_le_add_right inf_le_left (-g)) g).trans_eq (by simp [add_assoc])
  have hw_orth : w ⊓ (-g + w + g) = 0 :=
    le_antisymm ((inf_comm w _).trans_le ((inf_le_inf h1 inf_le_right).trans hxy.le))
      (le_inf hw0 (by simpa using map_nonneg (OrderAddMonoidIso.conj (-g)) hw0))
  exact eq_zero_of_forall_nsmul_le hw0 hg (nsmul_le_of_inf_conj_eq_zero hg hw_orth)

/-- Every polar `AddSubgroup.polar s` in an Archimedean $\ell$-group is normal. -/
theorem IsArchimedeanLatticeGroup.normal_polar [IsArchimedeanLatticeGroup G] (s : Set G) :
    (AddSubgroup.polar s).Normal where
  conj_mem x hx g := AddSubgroup.mem_polar_iff.mpr fun z hz ↦ by
    have h1 := orth_conj_neg_add_nonneg (abs_nonneg x) (abs_nonneg z) (negPart_nonneg g)
      (AddSubgroup.mem_polar_iff.mp hx z hz)
    have h2 := orth_conj_add_neg_nonneg
      (by simpa using map_nonneg (OrderAddMonoidIso.conj (-g⁻)) (abs_nonneg x))
      (abs_nonneg z) (posPart_nonneg g) h1
    have hconj_eq : |g + x + -g| = g⁺ + (-g⁻ + |x| + g⁻) + -g⁺ := by
      calc |g + x + -g| = -(-g) + |x| + (-g) := by simpa using (conj_abs (-g) x).symm
        _ = (g⁺ - g⁻) + |x| + -(g⁺ - g⁻) := by
            rw [neg_neg]; conv_lhs => rw [← posPart_sub_negPart g]
        _ = g⁺ + (-g⁻ + |x| + g⁻) + -g⁺ := by
            rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg]; simp [add_assoc]
    rwa [hconj_eq]
namespace IsArchimedeanLatticeGroup

/-- Every polar `AddSubgroup.polar s` in an Archimedean $\ell$-group is an $\ell$-ideal. -/
instance isLatticeIdeal_polar [IsArchimedeanLatticeGroup G] (s : Set G) :
    AddSubgroup.IsLatticeIdeal G (AddSubgroup.polar s) where toNormal := normal_polar s

end IsArchimedeanLatticeGroup
private lemma mk_polar_singleton_le_of_le [IsArchimedeanLatticeGroup G]
    {y₁ y₂ a b : G} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hle : y₂ ≤ y₁)
    (hab : (a : G ⧸ AddSubgroup.polar {y₁}) ≤ (b : G ⧸ AddSubgroup.polar {y₁})) :
    (a : G ⧸ AddSubgroup.polar {y₂}) ≤ (b : G ⧸ AddSubgroup.polar {y₂}) := by
  let I₁ := AddSubgroup.polar {y₁}; let I₂ := AddSubgroup.polar {y₂}
  have hsub : I₁ ≤ (LatticeAddMonoidHom.mkQ I₂ : G →+ G ⧸ I₂).ker := by
    rw [LatticeAddMonoidHom.ker_mkQ]; intro g hg; rw [AddSubgroup.mem_polar_iff] at hg ⊢
    intro t ht; rw [Set.mem_singleton_iff.mp ht, abs_of_nonneg hy₂]
    have hg1 : |g| ⊓ y₁ = 0 := by simpa [abs_of_nonneg hy₁] using hg y₁ (Set.mem_singleton y₁)
    exact le_antisymm ((inf_le_inf_left |g| hle).trans hg1.le) (le_inf (abs_nonneg g) hy₂)
  simpa [I₁, I₂] using OrderHomClass.mono ((LatticeAddMonoidHom.mkQ I₂).quotientLift I₁ hsub) hab

private lemma not_le_zero_mk_polar_singleton {y z : G}
    [AddSubgroup.IsLatticeIdeal G (AddSubgroup.polar {y})] (hy : 0 < y) (hyz : y ≤ z)
    (hz : (z : G ⧸ AddSubgroup.polar {y}) ≤ 0) : False := by
  let π := LatticeAddMonoidHom.mkQ (AddSubgroup.polar {y})
  have h0le : (0 : G ⧸ AddSubgroup.polar {y}) ≤ (y : G ⧸ AddSubgroup.polar {y}) := by
    simpa [π] using OrderHomClass.mono π hy.le
  have hy_mem : y ∈ AddSubgroup.polar {y} := (QuotientAddGroup.eq_zero_iff y).mp
    (le_antisymm ((OrderHomClass.mono π hyz).trans hz) h0le)
  have hy_orth := AddSubgroup.mem_polar_iff.mp hy_mem y (Set.mem_singleton y)
  rw [abs_of_nonneg hy.le, inf_idem] at hy_orth; exact hy.ne' hy_orth

/-- **Polar-Sandwich Lemma**: for `0 < y₀ ≤ x` and `0 ≤ b`, some `0 < y ≤ y₀` and `m : ℕ` satisfy
`(m • x : G ⧸ polar {y}) ≤ b ≤ (m + 1) • x`, with equality when `x` is singular. -/
theorem IsArchimedeanLatticeGroup.exists_polar_nsmul_sandwich [IsArchimedeanLatticeGroup G]
    {x y₀ b : G} (hy₀_pos : 0 < y₀) (hy₀_le : y₀ ≤ x) (hb : 0 ≤ b) :
    ∃ (y : G) (m : ℕ), 0 < y ∧ y ≤ y₀ ∧
      ((m • x : G) : G ⧸ AddSubgroup.polar {y}) ≤ (b : G ⧸ AddSubgroup.polar {y}) ∧
      (b : G ⧸ AddSubgroup.polar {y}) ≤ (((m + 1) • x : G) : G ⧸ AddSubgroup.polar {y}) ∧
      ((∀ z : G, 0 ≤ z → z ≤ x → z ⊓ (-z + x) = 0) →
        (b : G ⧸ AddSubgroup.polar {y}) = ((m • x : G) : G ⧸ AddSubgroup.polar {y})) := by
  let I₀ := AddSubgroup.polar {y₀}; let π₀ := LatticeAddMonoidHom.mkQ I₀
  have hnotall : ¬ ∀ m : ℕ, m • (x : G ⧸ I₀) ≤ (b : G ⧸ I₀) := fun hall ↦ hy₀_pos.ne' <|
    eq_zero_of_forall_nsmul_le hy₀_pos.le hb fun m ↦ by
      have hm2 : m • (y₀ : G ⧸ I₀) ≤ (b : G ⧸ I₀) :=
        (nsmul_le_nsmul_right (OrderHomClass.mono π₀ hy₀_le) m).trans (hall m)
      have hm3 : (0 : G ⧸ I₀) ≤ ((-(m • y₀) + b : G) : G ⧸ I₀) := by
        have h := add_le_add_right hm2 (-(m • (y₀ : G ⧸ I₀)))
        rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add] at h
        simpa using h
      have horth : (-(m • y₀) + b)⁻ ⊓ y₀ = 0 := by
        have h := AddSubgroup.mem_polar_iff.mp
          ((QuotientAddGroup.nonneg_iff_negPart_mem I₀).mp hm3) y₀ (Set.mem_singleton y₀)
        rwa [abs_of_nonneg (negPart_nonneg _), abs_of_nonneg hy₀_pos.le] at h
      have horth_m : (-(m • y₀) + b)⁻ ⊓ (m • y₀) = 0 := by
        simpa using nsmul_inf_nsmul_eq_zero horth 1 m
      have hle_m : (-(m • y₀) + b)⁻ ≤ m • y₀ := sup_le
        (by rw [neg_add_rev, neg_neg]; exact add_le_of_nonpos_left (neg_nonpos.mpr hb))
        (nsmul_nonneg hy₀_pos.le m)
      have hnonneg : 0 ≤ -(m • y₀) + b := by
        rw [← posPart_sub_negPart (-(m • y₀) + b), (inf_eq_left.mpr hle_m).symm.trans horth_m,
          sub_zero]; exact posPart_nonneg _
      simpa using add_le_add_right hnonneg (m • y₀)
  push Not at hnotall; obtain ⟨m₀, hm₀⟩ := hnotall
  have hex :
      ∃ m : ℕ, m • (x : G ⧸ I₀) ≤ (b : G ⧸ I₀) ∧ ¬ (m + 1) • (x : G ⧸ I₀) ≤ (b : G ⧸ I₀) := by
    induction m₀ with
    | zero => exfalso; apply hm₀; rw [zero_nsmul]; simpa [π₀] using OrderHomClass.mono π₀ hb
    | succ m ih =>
      by_cases hm : m • (x : G ⧸ I₀) ≤ (b : G ⧸ I₀)
      · exact ⟨m, hm, hm₀⟩
      · exact ih hm
  obtain ⟨m, hmx, hm1x⟩ := hex
  set u := -b + (m + 1) • x with hu_def; set y := u⁺ ⊓ y₀
  have hy0 : 0 ≤ y := le_inf (posPart_nonneg u) hy₀_pos.le
  have hy_ne : y ≠ 0 := fun h0 ↦ hm1x <| by
    have hu_mem : u⁺ ∈ I₀ := AddSubgroup.mem_polar_iff.mpr fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht, abs_of_nonneg (posPart_nonneg u), abs_of_nonneg hy₀_pos.le]
      exact h0
    have h0le : (0 : G ⧸ I₀) ≤ ((-u : G) : G ⧸ I₀) :=
      (QuotientAddGroup.nonneg_iff_negPart_mem I₀).mpr (by rwa [negPart_neg])
    rw [show -u = -((m + 1) • x) + b by rw [hu_def, neg_add_rev, neg_neg],
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_nsmul] at h0le
    simpa using add_le_add_right h0le ((m + 1) • (x : G ⧸ I₀))
  have hy_pos : 0 < y := lt_of_le_of_ne hy0 hy_ne.symm
  let I := AddSubgroup.polar {y}; let π := LatticeAddMonoidHom.mkQ I
  rw [← QuotientAddGroup.mk_nsmul] at hmx
  have hlo : ((m • x : G) : G ⧸ I) ≤ (b : G ⧸ I) :=
    mk_polar_singleton_le_of_le hy₀_pos.le hy0 inf_le_right hmx
  have huneg_mem : u⁻ ∈ I := AddSubgroup.mem_polar_iff.mpr fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht, abs_of_nonneg (negPart_nonneg u), abs_of_nonneg hy0]
    exact le_antisymm ((inf_le_inf_left u⁻ (inf_le_left : y ≤ u⁺)).trans
      (inf_comm u⁻ u⁺ ▸ posPart_inf_negPart_eq_zero u).le) (le_inf (negPart_nonneg u) hy0)
  have hhi : (b : G ⧸ I) ≤ (((m + 1) • x : G) : G ⧸ I) := by
    simpa [hu_def, ← QuotientAddGroup.mk_add] using
      add_le_add_right ((QuotientAddGroup.nonneg_iff_negPart_mem I).mpr huneg_mem) (b : G ⧸ I)
  refine ⟨y, m, hy_pos, inf_le_right, hlo, hhi, fun hsing ↦ ?_⟩
  have hlo_smul : m • (x : G ⧸ I) ≤ (b : G ⧸ I) := by simpa [QuotientAddGroup.mk_nsmul] using hlo
  have hx0 : 0 ≤ x := hy₀_pos.le.trans hy₀_le; set z := u⁺ ⊓ x
  have hzx : z ≤ x := inf_le_right
  have hzx_nonneg : 0 ≤ -z + x := by simpa using add_le_add_right hzx (-z)
  have hxz_mem : -z + x ∈ I := AddSubgroup.mem_polar_iff.mpr fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht, abs_of_nonneg hzx_nonneg, abs_of_nonneg hy0]
    exact le_antisymm ((inf_le_inf_left (-z + x) (le_inf inf_le_left (inf_le_right.trans hy₀_le)))
      |>.trans (inf_comm (-z + x) z ▸ hsing z (le_inf (posPart_nonneg u) hx0) inf_le_right).le)
      (le_inf hzx_nonneg hy0)
  have hu_mk : (u : G ⧸ I) = (-(b : G ⧸ I) + m • (x : G ⧸ I)) + (x : G ⧸ I) := by
    rw [hu_def, succ_nsmul, ← add_assoc, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
      QuotientAddGroup.mk_neg, QuotientAddGroup.mk_nsmul]
  have hmu_le : (u : G ⧸ I) ≤ (x : G ⧸ I) := hu_mk.trans_le
    ((add_le_add_left (by simpa using add_le_add_right hlo_smul (-(b : G ⧸ I))) _).trans_eq
      (zero_add _))
  have hmup_le : (u⁺ : G ⧸ I) ≤ (x : G ⧸ I) := by
    change π u⁺ ≤ π x; rw [map_posPart]
    exact sup_le hmu_le (by simpa [π] using OrderHomClass.mono π hx0)
  have hmk_uz : (z : G ⧸ I) = (u⁺ : G ⧸ I) := by
    change ((u⁺ ⊓ x : G) : G ⧸ I) = (u⁺ : G ⧸ I); rw [QuotientAddGroup.mk_inf]
    exact inf_eq_left.mpr hmup_le
  have hmk_uneg : (u⁻ : G ⧸ I) = 0 := (QuotientAddGroup.eq_zero_iff u⁻).mpr huneg_mem
  have hmk_u : (u : G ⧸ I) = (x : G ⧸ I) := by
    calc (u : G ⧸ I) = ((u⁺ - u⁻ : G) : G ⧸ I) := by rw [posPart_sub_negPart]
      _ = (u⁺ : G ⧸ I) - (u⁻ : G ⧸ I) := QuotientAddGroup.mk_sub I u⁺ u⁻
      _ = (x : G ⧸ I) := by rw [hmk_uneg, sub_zero, ← hmk_uz, QuotientAddGroup.eq.mpr hxz_mem]
  rw [hu_mk] at hmk_u
  simpa [add_assoc, ← QuotientAddGroup.mk_nsmul] using
    (congrArg ((b : G ⧸ I) + ·) (by simpa using congrArg (· + -(x : G ⧸ I)) hmk_u :
      -(b : G ⧸ I) + m • (x : G ⧸ I) = 0)).symm

/-- **Iwasawa–Birkhoff Theorem**: every Archimedean additive $\ell$-group is commutative. -/
theorem IsArchimedeanLatticeGroup.add_comm [IsArchimedeanLatticeGroup G] (a b : G) :
    a + b = b + a := by
  have hcone_le : ∀ ⦃u v : G⦄, 0 ≤ u → 0 ≤ v → u + v ≤ v + u := by
    intro u v hu hv; by_contra hnot; set c := ((u + v) - (v + u))⁺
    have hc_pos : 0 < c := lt_of_le_of_ne (posPart_nonneg _) <| Ne.symm fun h0 ↦
      hnot (sub_nonpos.mp (posPart_eq_zero.mp h0))
    by_cases h3 : ∃ w : G, 0 < w ∧ 3 • w ≤ c
    · obtain ⟨w, hw_pos, hw_3⟩ := h3
      obtain ⟨y₁, k, hy₁_pos, hy₁_le, hk_lo, hk_hi, _⟩ :=
        exists_polar_nsmul_sandwich hw_pos le_rfl hu
      obtain ⟨y₂, m, hy₂_pos, hy₂_le, hm_lo, hm_hi, _⟩ :=
        exists_polar_nsmul_sandwich hy₁_pos hy₁_le hv
      let I₂ := AddSubgroup.polar {y₂}; let π₂ := LatticeAddMonoidHom.mkQ I₂
      set qw : G ⧸ I₂ := (w : G ⧸ I₂); set qu : G ⧸ I₂ := (u : G ⧸ I₂)
      set qv : G ⧸ I₂ := (v : G ⧸ I₂)
      have hk_lo2 : k • qw ≤ qu := by
        simpa [I₂, qw, qu, QuotientAddGroup.mk_nsmul] using
          mk_polar_singleton_le_of_le hy₁_pos.le hy₂_pos.le hy₂_le hk_lo
      have hk_hi2 : qu ≤ (k + 1) • qw := by
        simpa [I₂, qw, qu, QuotientAddGroup.mk_nsmul] using
          mk_polar_singleton_le_of_le hy₁_pos.le hy₂_pos.le hy₂_le hk_hi
      have hm_lo2 : m • qw ≤ qv := by simpa [I₂, qw, qv, QuotientAddGroup.mk_nsmul] using hm_lo
      have hm_hi2 : qv ≤ (m + 1) • qw := by
        simpa [I₂, qw, qv, QuotientAddGroup.mk_nsmul] using hm_hi
      have h1 : qu + qv ≤ (k + m + 2) • qw :=
        (add_le_add hk_hi2 hm_hi2).trans_eq (by rw [← add_nsmul]; congr 1; omega)
      have h2 : (k + m) • qw ≤ qv + qu :=
        (show (k + m) • qw = m • qw + k • qw by rw [← add_nsmul]; congr 1; omega).trans_le
          (add_le_add hm_lo2 hk_lo2)
      have h2neg : -(qv + qu) ≤ -((k + m) • qw) := by
        simpa [add_assoc] using
          add_le_add_left (add_le_add_right h2 (-(qv + qu))) (-((k + m) • qw))
      have hdiff_le : (qu + qv) - (qv + qu) ≤ 2 • qw :=
        (show (qu + qv) - (qv + qu) ≤ (k + m + 2) • qw + -((k + m) • qw) by
          simpa [sub_eq_add_neg] using add_le_add h1 h2neg).trans_eq
          (by rw [show k + m + 2 = 2 + (k + m) by omega, add_nsmul]; simp [add_assoc])
      have hc_le : (c : G ⧸ I₂) ≤ 2 • qw := by
        change π₂ c ≤ 2 • qw; rw [map_posPart]
        exact sup_le (by simpa [π₂, qu, qv] using hdiff_le)
          (nsmul_nonneg (by simpa [π₂, qw] using OrderHomClass.mono π₂ hw_pos.le) 2)
      have hw3_mk : 3 • qw ≤ (c : G ⧸ I₂) := by
        simpa [π₂, qw, map_nsmul] using OrderHomClass.mono π₂ hw_3
      exact not_le_zero_mk_polar_singleton hy₂_pos (hy₂_le.trans hy₁_le)
        (le_of_add_le_add_left (a := 2 • qw) (by simpa [succ_nsmul] using hw3_mk.trans hc_le))
    · push Not at h3
      have hex_no2 : ∃ w : G, 0 < w ∧ w ≤ c ∧ ∀ z : G, 0 < z → ¬ 2 • z ≤ w := by
        by_cases h2c : ∃ w : G, 0 < w ∧ 2 • w ≤ c
        · obtain ⟨w, hw_pos, hw2⟩ := h2c
          refine ⟨w, hw_pos, (le_add_of_nonneg_right hw_pos.le).trans
            ((two_nsmul w).symm.trans_le hw2), fun z hz hz2 ↦ h3 z hz ?_⟩
          exact (show 3 • z ≤ 4 • z by simpa [succ_nsmul] using add_le_add_right hz.le (3 • z))
            |>.trans ((mul_nsmul z 2 2).symm ▸ (nsmul_le_nsmul_right hz2 2).trans hw2)
        · push Not at h2c; exact ⟨c, hc_pos, le_rfl, h2c⟩
      obtain ⟨w, hw_pos, hw_le_c, hno2⟩ := hex_no2
      have hsing : ∀ z : G, 0 ≤ z → z ≤ w → z ⊓ (-z + w) = 0 := fun z hz0 hzw ↦ by
        have hzw0 : 0 ≤ -z + w := by simpa using add_le_add_right hzw (-z)
        refine le_antisymm ?_ (le_inf hz0 hzw0); by_contra hpos
        refine hno2 (z ⊓ (-z + w))
          (lt_of_le_of_ne (le_inf hz0 hzw0) (Ne.symm fun h0 ↦ hpos h0.le)) ?_
        rw [two_nsmul]
        exact (add_le_add inf_le_left inf_le_right).trans_eq (add_neg_cancel_left z w)
      obtain ⟨y₁, k, hy₁_pos, hy₁_le, _, _, hk_eq⟩ :=
        exists_polar_nsmul_sandwich hw_pos le_rfl hu
      obtain ⟨y₂, m, hy₂_pos, hy₂_le, _, _, hm_eq⟩ :=
        exists_polar_nsmul_sandwich hy₁_pos hy₁_le hv
      let I₂ := AddSubgroup.polar {y₂}; let π₂ := LatticeAddMonoidHom.mkQ I₂
      have hqu : (u : G ⧸ I₂) = k • (w : G ⧸ I₂) := by
        simpa [I₂, QuotientAddGroup.mk_nsmul] using le_antisymm
          (mk_polar_singleton_le_of_le hy₁_pos.le hy₂_pos.le hy₂_le (hk_eq hsing).le)
          (mk_polar_singleton_le_of_le hy₁_pos.le hy₂_pos.le hy₂_le (hk_eq hsing).ge)
      have hqv : (v : G ⧸ I₂) = m • (w : G ⧸ I₂) := by
        simpa [I₂, QuotientAddGroup.mk_nsmul] using hm_eq hsing
      have hcomm_uv : (((u + v) - (v + u) : G) : G ⧸ I₂) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hqu, hqv,
          ← add_nsmul, ← add_nsmul, Nat.add_comm k m, sub_self]
      have hqc_0 : (c : G ⧸ I₂) = 0 := by
        change π₂ c = 0
        rw [map_posPart, show π₂ ((u + v) - (v + u)) = 0 from hcomm_uv, posPart_zero]
      exact not_le_zero_mk_polar_singleton hy₂_pos ((hy₂_le.trans hy₁_le).trans hw_le_c) hqc_0.le
  have hcone_comm : ∀ ⦃u v : G⦄, 0 ≤ u → 0 ≤ v → AddCommute u v := fun u v hu hv ↦
    le_antisymm (hcone_le hu hv) (hcone_le hv hu)
  simpa [← sub_eq_add_neg, posPart_sub_negPart] using
    (((hcone_comm (posPart_nonneg a) (posPart_nonneg b)).add_left
      (hcone_comm (negPart_nonneg a) (posPart_nonneg b)).neg_left).add_right
      ((hcone_comm (posPart_nonneg a) (negPart_nonneg b)).neg_right.add_left
        (hcone_comm (negPart_nonneg a) (negPart_nonneg b)).neg_left.neg_right)).eq

variable (G) in
/-- Canonical `AddCommGroup` structure on an Archimedean $\ell$-group via Iwasawa's theorem. -/
@[instance_reducible]
def AddCommGroup.ofIsArchimedeanLatticeGroup [IsArchimedeanLatticeGroup G] : AddCommGroup G where
  toAddGroup := ‹AddGroup G›
  add_comm := IsArchimedeanLatticeGroup.add_comm
end IwasawaCommutativity
section MaximalIdealRealCharacters
namespace AddSubgroup.IsMaximalLatticeIdeal

/-- The quotient `A ⧸ M` modulo a maximal $\ell$-ideal `M` is Archimedean. -/
instance instIsArchimedeanLatticeGroupQuotient
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] (M : AddSubgroup A)
    [hM : AddSubgroup.IsMaximalLatticeIdeal A M] :
    IsArchimedeanLatticeGroup (A ⧸ M) where
  eq_zero_of_forall_nsmul_le := Quotient.ind₂ fun a b ha _ hbound ↦ by
    let π := LatticeAddMonoidHom.mkQ M; change (a : A ⧸ M) = 0
    have ha0 : (0 : A ⧸ M) ≤ (a : A ⧸ M) := ha
    by_contra ha_ne; set a' := a⁺
    have ha'_eq : (a' : A ⧸ M) = (a : A ⧸ M) := by
      change π a⁺ = (a : A ⧸ M); rw [map_posPart]; exact sup_eq_left.mpr ha0
    have ha'M : a' ∉ M := fun hmem ↦ ha_ne (ha'_eq ▸ (QuotientAddGroup.eq_zero_iff a').mpr hmem)
    let J : AddSubgroup A :=
      { carrier := {z : A | ∃ p ∈ M, 0 ≤ p ∧ ∃ n : ℕ, |z| ≤ p + n • a'}
        zero_mem' := ⟨0, M.zero_mem, le_rfl, 0, by simp⟩
        add_mem' := fun {x y} ⟨p₁, hp₁, hp₁0, m, hm⟩ ⟨p₂, hp₂, hp₂0, n, hn⟩ ↦
          ⟨p₁ + p₂, M.add_mem hp₁ hp₂, add_nonneg hp₁0 hp₂0, m + n,
            (abs_add_le x y).trans ((add_le_add hm hn).trans_eq (by rw [add_nsmul]; ac_rfl))⟩
        neg_mem' := fun {x} ⟨p, hp, hp0, n, hn⟩ ↦ ⟨p, hp, hp0, n, by simpa [abs_neg] using hn⟩ }
    have hJconv : AddSubgroup.IsConvexLatticeSubgroup A J := by
      rw [AddSubgroup.isConvexLatticeSubgroup_iff_abs_le]
      rintro x y hxy ⟨p, hp, hp0, n, hn⟩; exact ⟨p, hp, hp0, n, hxy.trans hn⟩
    let _ : AddSubgroup.IsLatticeIdeal A J := hJconv.toIsLatticeIdeal J
    have hMJ : M ≤ J := fun x hx ↦
      ⟨|x|, AddSubgroup.IsConvexLatticeSubgroup.abs_mem hx, abs_nonneg x, 0, by simp⟩
    have ha'J : a' ∈ J :=
      ⟨0, M.zero_mem, le_rfl, 1, by rw [zero_add, one_nsmul, abs_of_nonneg (posPart_nonneg a)]⟩
    obtain ⟨p, hpM, _, n, hbp⟩ : b ∈ J :=
      ((hM.eq_or_eq_top hMJ).resolve_left fun hEq ↦ ha'M (hEq ▸ ha'J)) ▸ trivial
    have hqb_le : (b : A ⧸ M) ≤ n • (a : A ⧸ M) := by
      have hp0 : (p : A ⧸ M) = 0 := (QuotientAddGroup.eq_zero_iff p).mpr hpM
      simpa [π, map_add, map_nsmul, hp0, ha'_eq] using
        OrderHomClass.mono π ((le_abs_self b).trans hbp)
    have hlt : n • (a : A ⧸ M) < (n + 1) • (a : A ⧸ M) := by
      rw [succ_nsmul]; refine lt_of_le_of_ne (le_add_of_nonneg_right ha0) fun hEq ↦ ha_ne ?_
      simpa [add_assoc] using (congrArg (-(n • (a : A ⧸ M)) + ·) hEq).symm
    exact (hlt.trans_le ((hbound (n + 1)).trans hqb_le)).false

end AddSubgroup.IsMaximalLatticeIdeal
/-- Unique injective `LatticeAddMonoidHom L ℝ` sending `e ↦ 1` (`0 < e`) when `L` is Archimedean. -/
theorem IsArchimedeanLatticeGroup.existsUnique_latticeAddMonoidHom_real_of_pos
    {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]
    [htot : Std.Total (α := L) (· ≤ ·)] [IsArchimedeanLatticeGroup L] {e : L} (he : 0 < e) :
    ∃! f : LatticeAddMonoidHom L ℝ, Function.Injective f ∧ f e = 1 := by
  classical
  let lin : LinearOrder L := Lattice.toLinearOrder L
  let _ : One L := ⟨e⟩; have _ : ZeroLEOneClass L := ⟨he.le⟩; have _ : NeZero (1 : L) := ⟨he.ne'⟩
  have hArch : @Archimedean L _ lin.toPartialOrder :=
    (@isArchimedeanLatticeGroup_iff_archimedean L _ lin _).mp ‹_›
  let φ : L →+o ℝ := @Archimedean.embedReal L _ lin _ _ _ _ hArch
  let f : LatticeAddMonoidHom L ℝ := LatticeAddMonoidHom.ofMapSup φ.toAddMonoidHom fun a b ↦ by
    change φ (a ⊔ b) = φ a ⊔ φ b; rcases htot.total a b with hab | hba
    · rw [sup_eq_right.mpr hab]; exact (sup_eq_right.mpr (φ.monotone' hab)).symm
    · rw [sup_eq_left.mpr hba]; exact (sup_eq_left.mpr (φ.monotone' hba)).symm
  have hfe : f e = 1 := @Archimedean.embedReal_one L _ lin _ _ _ _ hArch
  refine ⟨f, ⟨@Archimedean.embedReal_injective L _ lin _ _ _ _ hArch, hfe⟩, fun g ⟨_, hge⟩ ↦ ?_⟩
  have hnotlt : ∀ (s₁ s₂ : LatticeAddMonoidHom L ℝ),
      s₁ e = 1 → s₂ e = 1 → ∀ x : L, ¬ s₁ x < s₂ x := fun s₁ s₂ h₁ h₂ x hlt ↦ by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    rw [q.cast_def, lt_div_iff₀ hden_pos] at hq₁; rw [q.cast_def, div_lt_iff₀ hden_pos] at hq₂
    rcases htot.total (q.num • e) (q.den • x) with hle | hle
    · have h0 := OrderHomClass.mono s₁ hle
      rw [map_zsmul, map_nsmul, h₁, zsmul_eq_mul, mul_one, nsmul_eq_mul] at h0; linarith
    · have h0 := OrderHomClass.mono s₂ hle
      rw [map_nsmul, map_zsmul, h₂, zsmul_eq_mul, mul_one, nsmul_eq_mul] at h0; linarith
  ext x; exact le_antisymm (not_lt.mp (hnotlt f g hfe hge x)) (not_lt.mp (hnotlt g f hge hfe x))

/-- Every totally ordered Archimedean commutative $\ell$-group embeds into `ℝ`. -/
theorem IsArchimedeanLatticeGroup.exists_latticeAddMonoidHom_real_injective
    (L : Type*) [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]
    [Std.Total (α := L) (· ≤ ·)] [IsArchimedeanLatticeGroup L] :
    ∃ f : LatticeAddMonoidHom L ℝ, Function.Injective f := by
  rcases subsingleton_or_nontrivial L with _ | _
  · exact ⟨⟨0, fun _ _ ↦ (sup_idem (0 : ℝ)).symm, fun _ _ ↦ (inf_idem (0 : ℝ)).symm⟩,
      Function.injective_of_subsingleton _⟩
  · obtain ⟨g, hg⟩ := exists_ne (0 : L)
    have hpos : 0 < |g| := lt_of_le_of_ne (abs_nonneg g) (Ne.symm fun h0 ↦ hg <|
      le_antisymm ((le_abs_self g).trans h0.le) (neg_nonpos.mp ((neg_le_abs g).trans h0.le)))
    obtain ⟨f, ⟨hf, _⟩, _⟩ := existsUnique_latticeAddMonoidHom_real_of_pos hpos
    exact ⟨f, hf⟩

/-- For a maximal $\ell$-ideal `M` of `A`, `A ⧸ M` embeds injectively into `ℝ`. -/
theorem AddSubgroup.IsMaximalLatticeIdeal.exists_quotient_latticeAddMonoidHom_real_injective
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] (M : AddSubgroup A)
    [AddSubgroup.IsMaximalLatticeIdeal A M] :
    ∃ φ : LatticeAddMonoidHom (A ⧸ M) ℝ, Function.Injective φ :=
  IsArchimedeanLatticeGroup.exists_latticeAddMonoidHom_real_injective (A ⧸ M)

private theorem existsUnique_real_hom_of_nonneg_notMem
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] (M : AddSubgroup A)
    [AddSubgroup.IsMaximalLatticeIdeal A M] {a : A} (ha0 : 0 ≤ a) (haM : a ∉ M) :
    ∃! f : LatticeAddMonoidHom A ℝ, (f : A →+ ℝ).ker = M ∧ f a = 1 := by
  let π := LatticeAddMonoidHom.mkQ M
  have he : (0 : A ⧸ M) < (a : A ⧸ M) :=
    lt_of_le_of_ne (by simpa [π] using OrderHomClass.mono π ha0)
    fun hEq ↦ haM ((QuotientAddGroup.eq_zero_iff a).mp hEq.symm)
  obtain ⟨φ, ⟨hφ_inj, hφ_e⟩, hφ_uniq⟩ :=
    IsArchimedeanLatticeGroup.existsUnique_latticeAddMonoidHom_real_of_pos he
  refine ⟨φ.comp π, ⟨?_, hφ_e⟩, fun g ⟨hg_ker, hg_a⟩ ↦ ?_⟩
  · ext x; rw [AddMonoidHom.mem_ker]; change φ (x : A ⧸ M) = 0 ↔ x ∈ M
    exact ⟨fun hfx ↦ (QuotientAddGroup.eq_zero_iff x).mp (hφ_inj (hfx.trans (map_zero φ).symm)),
      fun hxM ↦ by rw [(QuotientAddGroup.eq_zero_iff x).mpr hxM, map_zero]⟩
  · have hsub : M ≤ (g : A →+ ℝ).ker := hg_ker.symm.le; let ψ := g.quotientLift M hsub
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ hq
      induction q₁ using QuotientAddGroup.induction_on with | _ x =>
      induction q₂ using QuotientAddGroup.induction_on with | _ y =>
      apply QuotientAddGroup.eq.mpr; rw [← hg_ker, AddMonoidHom.mem_ker]; change g (-x + y) = 0
      have hxy : g x = g y := hq; rw [map_add, map_neg, hxy, neg_add_cancel]
    have hψ_eq : ψ = φ := hφ_uniq ψ ⟨hψ_inj, hg_a⟩
    calc g = ψ.comp π := (g.quotientLift_comp_mkQ M hsub).symm
      _ = φ.comp π := by rw [hψ_eq]

/-- Every maximal $\ell$-ideal `M` of `A` is the kernel of a real character sending some `a ↦ 1`. -/
theorem AddSubgroup.IsMaximalLatticeIdeal.exists_latticeAddMonoidHom_real
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] (M : AddSubgroup A)
    [hM : AddSubgroup.IsMaximalLatticeIdeal A M] :
    ∃ f : LatticeAddMonoidHom A ℝ, (f : A →+ ℝ).ker = M ∧ ∃ a : A, f a = 1 := by
  have hex : ∃ g : A, g ∉ M := by by_contra! hall; exact hM.ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨g, hgM⟩ := hex
  obtain ⟨f, ⟨hf_ker, hf_a⟩, _⟩ := existsUnique_real_hom_of_nonneg_notMem M (abs_nonneg g)
    fun h ↦ hgM (AddSubgroup.IsConvexLatticeSubgroup.abs_mem_iff.mp h)
  exact ⟨f, hf_ker, |g|, hf_a⟩

/-- Unique normalized real character with kernel `M` sending a strong order unit `u ↦ 1`. -/
theorem AddSubgroup.IsMaximalLatticeIdeal.existsUnique_latticeAddMonoidHom_real_of_isStrongOrderUnit
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] {u : A}
    (hu : Order.IsStrongOrderUnit u) (M : AddSubgroup A)
    [hM : AddSubgroup.IsMaximalLatticeIdeal A M] :
    ∃! f : LatticeAddMonoidHom A ℝ, (f : A →+ ℝ).ker = M ∧ f u = 1 :=
  existsUnique_real_hom_of_nonneg_notMem M hu.nonneg fun hmem ↦ hM.ne_top <| eq_top_iff.mpr
    ((Order.isStrongOrderUnit_iff_principalLatticeIdeal_eq_top.mp hu).2 ▸
      AddSubgroup.principalLatticeIdeal_le_iff.mpr hmem)

/-- The kernel of any nonzero `LatticeAddMonoidHom A ℝ` is a maximal $\ell$-ideal of `A`. -/
theorem LatticeAddMonoidHom.isMaximalLatticeIdeal_ker_of_ne_zero
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (f : LatticeAddMonoidHom A ℝ) (hf : ∃ a : A, f a ≠ 0) :
    AddSubgroup.IsMaximalLatticeIdeal A (f : A →+ ℝ).ker where
  ne_top htop := by obtain ⟨a, ha⟩ := hf; exact ha (show a ∈ (f : A →+ ℝ).ker from htop ▸ trivial)
  eq_or_eq_top J _ hker_le := by
    by_cases hJ_le : J ≤ (f : A →+ ℝ).ker
    · exact Or.inl (le_antisymm hJ_le hker_le)
    · right
      have hex : ∃ y ∈ J, y ∉ (f : A →+ ℝ).ker := by
        by_contra! hall; exact hJ_le fun y hy ↦ hall y hy
      obtain ⟨y, hyJ, hy_ker⟩ := hex
      have hfy_pos : 0 < f |y| := (LatticeHomClass.map_abs f y).symm ▸ abs_pos.mpr hy_ker
      refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (|f x| / f |y|); set z := |x| - N • |y|
      have hfz_nonpos : f z ≤ 0 := by
        change f (|x| - N • |y|) ≤ 0; rw [map_sub, map_nsmul, LatticeHomClass.map_abs]
        linarith [(div_lt_iff₀ hfy_pos).mp hN_gt, nsmul_eq_mul N (f |y|)]
      have hz_ker : z⁺ ∈ (f : A →+ ℝ).ker := by
        rw [AddMonoidHom.mem_ker]; change f z⁺ = 0; rw [map_posPart]
        exact sup_eq_right.mpr hfz_nonpos
      exact AddSubgroup.IsConvexLatticeSubgroup.mem_of_abs_le
        ((sub_le_iff_le_add.mp (le_posPart z)).trans (le_abs_self _))
        (J.add_mem (hker_le hz_ker)
          (J.nsmul_mem (AddSubgroup.IsConvexLatticeSubgroup.abs_mem hyJ) N))

/-- Maximal $\ell$-ideals of `A` are precisely the kernels of nonzero `LatticeAddMonoidHom A ℝ`. -/
theorem AddSubgroup.isMaximalLatticeIdeal_iff_exists_latticeAddMonoidHom_real
    {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] {M : AddSubgroup A} :
    AddSubgroup.IsMaximalLatticeIdeal A M ↔
      ∃ f : LatticeAddMonoidHom A ℝ, (∃ a : A, f a ≠ 0) ∧ (f : A →+ ℝ).ker = M :=
  ⟨fun hM ↦ let ⟨f, hf_ker, a, hfa⟩ := hM.exists_latticeAddMonoidHom_real M
    ⟨f, ⟨a, hfa.symm ▸ one_ne_zero⟩, hf_ker⟩,
   fun ⟨f, hf, hker⟩ ↦ hker ▸ f.isMaximalLatticeIdeal_ker_of_ne_zero hf⟩
end MaximalIdealRealCharacters
section RationalDivisibleHull
/-- 1-field wrapper around `DivisibleHull A` equipping $\mathbb{Q} \otimes_{\mathbb{Z}} A$ with its
fraction `Lattice` without diamonding with `DivisibleHull.instLinearOrder`. -/
structure LatticeDivisibleHull (A : Type*) [AddCommMonoid A] where
  /-- Construct an element of `LatticeDivisibleHull A` from `DivisibleHull A`. -/
  ofDivisibleHull ::
  /-- Underlying element of `DivisibleHull A`. -/
  toDivisibleHull : DivisibleHull A

namespace LatticeDivisibleHull
section GroupAndModule
variable {A : Type*} [AddCommGroup A]
/-- Extensionality for `LatticeDivisibleHull A`. -/
@[ext] theorem ext {x y : LatticeDivisibleHull A} (h : x.toDivisibleHull = y.toDivisibleHull) :
    x = y := by cases x; cases y; cases h; rfl

/-- Construct the fraction `m / s` in `LatticeDivisibleHull A`. -/
def mk (m : A) (s : ℕ+) : LatticeDivisibleHull A := ⟨DivisibleHull.mk m s⟩

/-- Definitional unfolding of `LatticeDivisibleHull.mk`. -/
lemma mk_def (m : A) (s : ℕ+) : mk m s = ⟨DivisibleHull.mk m s⟩ := rfl

/-- Underlying `DivisibleHull A` element of `LatticeDivisibleHull.mk m s`. -/
@[simp, grind =] lemma toDivisibleHull_mk (m : A) (s : ℕ+) :
    (mk m s).toDivisibleHull = DivisibleHull.mk m s := rfl

/-- Fraction induction principle for `LatticeDivisibleHull A`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : LatticeDivisibleHull A → Prop} (mk : ∀ m s, motive (mk m s)) :
    ∀ x, motive x := fun ⟨x⟩ ↦ DivisibleHull.ind (fun m s ↦ mk m s) x

/-- `AddCommGroup` structure on `LatticeDivisibleHull A` transported from `DivisibleHull A`. -/
instance instAddCommGroup : AddCommGroup (LatticeDivisibleHull A) :=
  let _ : Zero (LatticeDivisibleHull A) := ⟨⟨0⟩⟩
  let _ : Add (LatticeDivisibleHull A) := ⟨fun x y ↦ ⟨x.toDivisibleHull + y.toDivisibleHull⟩⟩
  let _ : Neg (LatticeDivisibleHull A) := ⟨fun x ↦ ⟨-x.toDivisibleHull⟩⟩
  let _ : Sub (LatticeDivisibleHull A) := ⟨fun x y ↦ ⟨x.toDivisibleHull - y.toDivisibleHull⟩⟩
  let _ : SMul ℕ (LatticeDivisibleHull A) := ⟨fun n x ↦ ⟨n • x.toDivisibleHull⟩⟩
  let _ : SMul ℤ (LatticeDivisibleHull A) := ⟨fun z x ↦ ⟨z • x.toDivisibleHull⟩⟩
  (show Function.Injective (toDivisibleHull (A := A)) from fun _ _ ↦ ext).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `toDivisibleHull` sends `0` to `0`. -/
@[simp, grind =] lemma toDivisibleHull_zero :
    (0 : LatticeDivisibleHull A).toDivisibleHull = 0 := rfl

/-- `toDivisibleHull` preserves addition. -/
@[simp, grind =] lemma toDivisibleHull_add (x y : LatticeDivisibleHull A) :
    (x + y).toDivisibleHull = x.toDivisibleHull + y.toDivisibleHull := rfl

/-- `toDivisibleHull` preserves negation. -/
@[simp, grind =] lemma toDivisibleHull_neg (x : LatticeDivisibleHull A) :
    (-x).toDivisibleHull = -x.toDivisibleHull := rfl

/-- `toDivisibleHull` preserves natural scalar multiplication. -/
@[simp, grind =] lemma toDivisibleHull_nsmul (n : ℕ) (x : LatticeDivisibleHull A) :
    (n • x).toDivisibleHull = n • x.toDivisibleHull := rfl

/-- `toDivisibleHull` preserves integer scalar multiplication. -/
@[simp, grind =] lemma toDivisibleHull_zsmul (z : ℤ) (x : LatticeDivisibleHull A) :
    (z • x).toDivisibleHull = z • x.toDivisibleHull := rfl

variable (A) in
/-- Additive isomorphism `LatticeDivisibleHull A ≃+ DivisibleHull A`. -/
def addEquivDivisibleHull : LatticeDivisibleHull A ≃+ DivisibleHull A :=
  { toFun := toDivisibleHull, invFun := ofDivisibleHull
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Forward evaluation of `LatticeDivisibleHull.addEquivDivisibleHull A`. -/
@[simp, grind =] lemma addEquivDivisibleHull_apply (x : LatticeDivisibleHull A) :
    addEquivDivisibleHull A x = x.toDivisibleHull := rfl

/-- Inverse evaluation of `LatticeDivisibleHull.addEquivDivisibleHull A`. -/
@[simp, grind =] lemma addEquivDivisibleHull_symm_apply (x : DivisibleHull A) :
    (addEquivDivisibleHull A).symm x = ofDivisibleHull x := rfl

/-- `Module ℚ` structure on `LatticeDivisibleHull A` transported from `DivisibleHull A`. -/
noncomputable instance instModuleRat : Module ℚ (LatticeDivisibleHull A) :=
  let _ : SMul ℚ (LatticeDivisibleHull A) := ⟨fun q x ↦ ⟨q • x.toDivisibleHull⟩⟩
  Function.Injective.module ℚ (addEquivDivisibleHull A).toAddMonoidHom
    (addEquivDivisibleHull A).injective (fun _ _ ↦ rfl)

/-- `toDivisibleHull` preserves rational scalar multiplication. -/
@[simp, grind =] lemma toDivisibleHull_qsmul (q : ℚ) (x : LatticeDivisibleHull A) :
    (q • x).toDivisibleHull = q • x.toDivisibleHull := rfl

/-- `IsDivisibleBy (LatticeDivisibleHull A) ℕ` instance induced by its `ℚ`-module structure. -/
instance instIsDivisibleByNat : IsDivisibleBy (LatticeDivisibleHull A) ℕ :=
  DivisibleHull.isDivisibleByNatOfModuleRat (LatticeDivisibleHull A)

/-- The fraction `0 / s` equals `0` in `LatticeDivisibleHull A`. -/
@[simp, grind =] lemma mk_zero (s : ℕ+) : mk (0 : A) s = 0 := ext (DivisibleHull.mk_zero s)

/-- Common-denominator addition in `LatticeDivisibleHull A`. -/
lemma mk_add_mk_same (m₁ m₂ : A) (s : ℕ+) : mk m₁ s + mk m₂ s = mk (m₁ + m₂) s :=
  ext DivisibleHull.mk_add_mk_left

/-- Natural scalar multiplication on a fraction `mk m s` in `LatticeDivisibleHull A`. -/
lemma nsmul_mk (n : ℕ) (m : A) (s : ℕ+) : n • mk m s = mk (n • m) s :=
  ext (DivisibleHull.nsmul_mk n m s)
end GroupAndModule
section LatticeAndUniversalProperty
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- Cross-multiplication criterion for equality of fractions in `LatticeDivisibleHull A`. -/
@[simp, grind =] theorem mk_eq_mk_iff {m m' : A} {s s' : ℕ+} :
    mk m s = mk m' s' ↔ s'.val • m = s.val • m' :=
  ⟨fun h ↦ DivisibleHull.mk_eq_mk_iff_smul_eq_smul.mp (congrArg toDivisibleHull h),
   fun h ↦ ext (DivisibleHull.mk_eq_mk_iff_smul_eq_smul.mpr h)⟩

private lemma mul_nsmul_smul_left {m m' : A} {s t s' t' : ℕ+}
    (h : DivisibleHull.mk m s = DivisibleHull.mk m' s') :
    (s'.val * t'.val) • (t.val • m) = (s.val * t.val) • (t'.val • m') := by
  rw [DivisibleHull.mk_eq_mk_iff_smul_eq_smul] at h
  simp_rw [smul_smul, mul_rotate s'.val, ← smul_smul, h, smul_smul]
  exact congrArg (· • m') (by ring)

private lemma mul_nsmul_smul_right {n n' : A} {s t s' t' : ℕ+}
    (h' : DivisibleHull.mk n t = DivisibleHull.mk n' t') :
    (s'.val * t'.val) • (s.val • n) = (s.val * t.val) • (s'.val • n') := by
  simpa only [mul_comm t'.val s'.val, mul_comm t.val s.val] using
    mul_nsmul_smul_left (s := t) (t := s) (s' := t') (t' := s') h'

/-- Fraction `Lattice` structure `(a / s) ⊔ (b / t) = ((t • a) ⊔ (s • b)) / (s * t)`. -/
instance instLattice : Lattice (LatticeDivisibleHull A) where
  le x y := DivisibleHull.liftOn₂ x.toDivisibleHull y.toDivisibleHull
    (fun m s n t ↦ t.val • m ≤ s.val • n) fun m n m' n' s t s' t' h h' ↦ by
      rw [propext_iff, ← (AddCommute.all _ _).nsmul_le_nsmul_iff (Nat.mul_pos s'.pos t'.pos),
        mul_nsmul_smul_left h, mul_nsmul_smul_right h',
        (AddCommute.all _ _).nsmul_le_nsmul_iff (Nat.mul_pos s.pos t.pos)]
  sup x y := DivisibleHull.liftOn₂ x.toDivisibleHull y.toDivisibleHull
    (fun m s n t ↦ mk ((t.val • m) ⊔ (s.val • n)) (s * t)) fun m n m' n' s t s' t' h h' ↦ by
      rw [mk_eq_mk_iff, PNat.mul_coe, PNat.mul_coe, (AddCommute.all _ _).nsmul_sup,
        (AddCommute.all _ _).nsmul_sup, mul_nsmul_smul_left h, mul_nsmul_smul_right h']
  inf x y := DivisibleHull.liftOn₂ x.toDivisibleHull y.toDivisibleHull
    (fun m s n t ↦ mk ((t.val • m) ⊓ (s.val • n)) (s * t)) fun m n m' n' s t s' t' h h' ↦ by
      rw [mk_eq_mk_iff, PNat.mul_coe, PNat.mul_coe, (AddCommute.all _ _).nsmul_inf,
        (AddCommute.all _ _).nsmul_inf, mul_nsmul_smul_left h, mul_nsmul_smul_right h']
  le_refl x := by induction x with | mk m s => exact le_rfl
  le_trans a b c hab hbc := by induction a with | mk ma sa => induction b with | mk mb sb =>
    induction c with | mk mc sc =>
    change sc.val • ma ≤ sa.val • mc
    rw [← (AddCommute.all _ _).nsmul_le_nsmul_iff sb.pos, smul_comm _ _ ma, smul_comm _ _ mc]
    have hab' := ((AddCommute.all _ _).nsmul_le_nsmul_iff sc.pos).mpr hab
    rw [smul_comm _ _ mb] at hab'
    exact hab'.trans (((AddCommute.all _ _).nsmul_le_nsmul_iff sa.pos).mpr hbc)
  le_antisymm a b hab hba := by induction a with | mk ma sa => induction b with | mk mb sb =>
    exact mk_eq_mk_iff.mpr (le_antisymm hab hba)
  le_sup_left a b := by induction a with | mk ma sa => induction b with | mk mb sb =>
    change (sa * sb).val • ma ≤ sa.val • ((sb.val • ma) ⊔ (sa.val • mb))
    rw [PNat.mul_coe, mul_smul]; exact nsmul_le_nsmul_right le_sup_left sa.val
  le_sup_right a b := by induction a with | mk ma sa => induction b with | mk mb sb =>
    change (sa * sb).val • mb ≤ sb.val • ((sb.val • ma) ⊔ (sa.val • mb))
    rw [PNat.mul_coe, mul_comm, mul_smul]; exact nsmul_le_nsmul_right le_sup_right sb.val
  sup_le a b c hac hbc := by induction a with | mk ma sa => induction b with | mk mb sb =>
    induction c with | mk mc sc =>
    change sc.val • ma ≤ sa.val • mc at hac; change sc.val • mb ≤ sb.val • mc at hbc
    change sc.val • ((sb.val • ma) ⊔ (sa.val • mb)) ≤ (sa * sb).val • mc
    rw [(AddCommute.all _ _).nsmul_sup]
    exact sup_le ((smul_comm _ _ _).trans_le ((nsmul_le_nsmul_right hac sb.val).trans_eq
        (by rw [PNat.mul_coe, mul_comm, mul_smul])))
      ((smul_comm _ _ _).trans_le ((nsmul_le_nsmul_right hbc sa.val).trans_eq
        (by rw [PNat.mul_coe, mul_smul])))
  inf_le_left a b := by induction a with | mk ma sa => induction b with | mk mb sb =>
    change sa.val • ((sb.val • ma) ⊓ (sa.val • mb)) ≤ (sa * sb).val • ma
    rw [PNat.mul_coe, mul_smul]; exact nsmul_le_nsmul_right inf_le_left sa.val
  inf_le_right a b := by induction a with | mk ma sa => induction b with | mk mb sb =>
    change sb.val • ((sb.val • ma) ⊓ (sa.val • mb)) ≤ (sa * sb).val • mb
    rw [PNat.mul_coe, mul_comm, mul_smul]; exact nsmul_le_nsmul_right inf_le_right sb.val
  le_inf c a b hca hcb := by induction c with | mk mc sc => induction a with | mk ma sa =>
    induction b with | mk mb sb =>
    change sa.val • mc ≤ sc.val • ma at hca; change sb.val • mc ≤ sc.val • mb at hcb
    change (sa * sb).val • mc ≤ sc.val • ((sb.val • ma) ⊓ (sa.val • mb))
    rw [(AddCommute.all _ _).nsmul_inf]
    exact le_inf ((by rw [PNat.mul_coe, mul_comm, mul_smul] :
        (sa * sb).val • mc = sb.val • (sa.val • mc)).trans_le
        ((nsmul_le_nsmul_right hca sb.val).trans_eq (smul_comm _ _ _)))
      ((by rw [PNat.mul_coe, mul_smul] :
        (sa * sb).val • mc = sa.val • (sb.val • mc)).trans_le
        ((nsmul_le_nsmul_right hcb sa.val).trans_eq (smul_comm _ _ _)))

/-- Cross-multiplication criterion for `≤` on fractions in `LatticeDivisibleHull A`. -/
@[simp, grind =] theorem mk_le_mk {m m' : A} {s s' : ℕ+} :
    mk m s ≤ mk m' s' ↔ s'.val • m ≤ s.val • m' := Iff.rfl

/-- Fraction formula for binary suprema in `LatticeDivisibleHull A`. -/
@[simp, grind =] theorem mk_sup_mk (m₁ m₂ : A) (s₁ s₂ : ℕ+) :
    mk m₁ s₁ ⊔ mk m₂ s₂ = mk ((s₂.val • m₁) ⊔ (s₁.val • m₂)) (s₁ * s₂) := rfl

/-- Fraction formula for binary infima in `LatticeDivisibleHull A`. -/
@[simp, grind =] theorem mk_inf_mk (m₁ m₂ : A) (s₁ s₂ : ℕ+) :
    mk m₁ s₁ ⊓ mk m₂ s₂ = mk ((s₂.val • m₁) ⊓ (s₁.val • m₂)) (s₁ * s₂) := rfl

/-- Common-denominator binary supremum in `LatticeDivisibleHull A`. -/
theorem mk_sup_mk_same (m₁ m₂ : A) (s : ℕ+) : mk m₁ s ⊔ mk m₂ s = mk (m₁ ⊔ m₂) s := by
  rw [mk_sup_mk, mk_eq_mk_iff, ← (AddCommute.all m₁ m₂).nsmul_sup, PNat.mul_coe, mul_smul]

/-- Common-denominator binary infimum in `LatticeDivisibleHull A`. -/
theorem mk_inf_mk_same (m₁ m₂ : A) (s : ℕ+) : mk m₁ s ⊓ mk m₂ s = mk (m₁ ⊓ m₂) s := by
  rw [mk_inf_mk, mk_eq_mk_iff, ← (AddCommute.all m₁ m₂).nsmul_inf, PNat.mul_coe, mul_smul]

/-- Translation-invariant order (`IsOrderedAddMonoid`) on `LatticeDivisibleHull A`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LatticeDivisibleHull A) where
  add_le_add_left a b hab c := by
    induction a with | mk ma sa => induction b with | mk mb sb => induction c with | mk mc sc =>
    rw [show mk ma sa = mk ((sb.val * sc.val) • ma) (sa * sb * sc) from mk_eq_mk_iff.mpr
        (by simp only [PNat.mul_coe, smul_smul]; exact congrArg (· • ma) (by ring)),
      show mk mb sb = mk ((sa.val * sc.val) • mb) (sa * sb * sc) from mk_eq_mk_iff.mpr
        (by simp only [PNat.mul_coe, smul_smul]; exact congrArg (· • mb) (by ring)),
      show mk mc sc = mk ((sa.val * sb.val) • mc) (sa * sb * sc) from mk_eq_mk_iff.mpr
        (by simp only [PNat.mul_coe, smul_smul]; exact congrArg (· • mc) (by ring)),
      mk_add_mk_same, mk_add_mk_same, mk_le_mk]
    refine nsmul_le_nsmul_right (add_le_add_left ?_ _) (sa * sb * sc).val
    simpa [smul_smul, mul_comm sc.val] using nsmul_le_nsmul_right (mk_le_mk.mp hab) sc.val

variable (A) in
/-- Canonical embedding `A → LatticeDivisibleHull A` (`a ↦ a / 1`) as a `LatticeAddMonoidHom`. -/
def coeLatticeAddMonoidHom : LatticeAddMonoidHom A (LatticeDivisibleHull A) where
  toAddMonoidHom :=
    { toFun := fun m ↦ mk m 1
      map_zero' := mk_zero 1
      map_add' := fun m₁ m₂ ↦ (mk_add_mk_same m₁ m₂ 1).symm }
  map_sup' m₁ m₂ := (mk_sup_mk_same m₁ m₂ 1).symm
  map_inf' m₁ m₂ := (mk_inf_mk_same m₁ m₂ 1).symm

/-- Definitional unfolding of `LatticeDivisibleHull.coeLatticeAddMonoidHom A`. -/
lemma coeLatticeAddMonoidHom_def : coeLatticeAddMonoidHom A =
    ⟨⟨⟨fun m ↦ mk m 1, mk_zero 1⟩, fun m₁ m₂ ↦ (mk_add_mk_same m₁ m₂ 1).symm⟩,
      fun m₁ m₂ ↦ (mk_sup_mk_same m₁ m₂ 1).symm, fun m₁ m₂ ↦ (mk_inf_mk_same m₁ m₂ 1).symm⟩ := rfl

/-- Evaluation of `LatticeDivisibleHull.coeLatticeAddMonoidHom A`. -/
@[simp, grind =] lemma coeLatticeAddMonoidHom_apply (m : A) :
    coeLatticeAddMonoidHom A m = mk m 1 := rfl

/-- The canonical embedding `LatticeDivisibleHull.coeLatticeAddMonoidHom A` is injective. -/
theorem coeLatticeAddMonoidHom_injective : Function.Injective (coeLatticeAddMonoidHom A) :=
  fun _ _ h ↦ by simpa using mk_eq_mk_iff.mp h

/-- The canonical embedding `LatticeDivisibleHull.coeLatticeAddMonoidHom A` reflects and preserves
`≤`. -/
lemma coeLatticeAddMonoidHom_le_iff {a b : A} :
    coeLatticeAddMonoidHom A a ≤ coeLatticeAddMonoidHom A b ↔ a ≤ b := by
  simp [coeLatticeAddMonoidHom_apply, mk_le_mk]
section UniversalProperty
variable {D : Type*} [AddCommGroup D] [Lattice D] [IsOrderedAddMonoid D] [IsDivisibleBy D ℕ]
/-- Canonical extension of `f : LatticeAddMonoidHom A D` to `LatticeDivisibleHull A`. -/
noncomputable def liftLatticeAddMonoidHom (f : LatticeAddMonoidHom A D) :
    LatticeAddMonoidHom (LatticeDivisibleHull A) D :=
  LatticeAddMonoidHom.ofMapSup
    ((DivisibleHull.liftAddMonoidHom f.toAddMonoidHom).comp
      (addEquivDivisibleHull A).toAddMonoidHom)
    fun x y ↦ by
      induction x with | mk m₁ s₁ => induction y with | mk m₂ s₂ =>
      rw [mk_sup_mk]
      change DivisibleHull.liftAddMonoidHom f.toAddMonoidHom
          (DivisibleHull.mk ((s₂.val • m₁) ⊔ (s₁.val • m₂)) (s₁ * s₂)) =
        DivisibleHull.liftAddMonoidHom f.toAddMonoidHom (DivisibleHull.mk m₁ s₁) ⊔
        DivisibleHull.liftAddMonoidHom f.toAddMonoidHom (DivisibleHull.mk m₂ s₂)
      apply nsmul_right_injective (s₁ * s₂).ne_zero; dsimp only
      rw [DivisibleHull.nsmul_liftAddMonoidHom_mk, (AddCommute.all _ _).nsmul_sup,
        PNat.mul_coe, mul_comm s₁.val s₂.val, mul_smul, DivisibleHull.nsmul_liftAddMonoidHom_mk,
        mul_comm s₂.val s₁.val, mul_smul, DivisibleHull.nsmul_liftAddMonoidHom_mk,
        LatticeAddMonoidHom.toAddMonoidHom_apply, map_sup f, map_nsmul, map_nsmul,
        LatticeAddMonoidHom.toAddMonoidHom_apply, LatticeAddMonoidHom.toAddMonoidHom_apply]

/-- Definitional unfolding of `LatticeDivisibleHull.liftLatticeAddMonoidHom f`. -/
lemma liftLatticeAddMonoidHom_def (f : LatticeAddMonoidHom A D) : liftLatticeAddMonoidHom f =
    ⟨(liftLatticeAddMonoidHom f).toAddMonoidHom, (liftLatticeAddMonoidHom f).map_sup',
      (liftLatticeAddMonoidHom f).map_inf'⟩ := rfl

/-- Characterization of `LatticeDivisibleHull.liftLatticeAddMonoidHom f` on `mk m s`. -/
lemma liftLatticeAddMonoidHom_mk_eq_iff (f : LatticeAddMonoidHom A D) (m : A) (s : ℕ+) {y : D} :
    liftLatticeAddMonoidHom f (mk m s) = y ↔ s.val • y = f m :=
  DivisibleHull.liftAddMonoidHom_mk_eq_iff f.toAddMonoidHom m s

/-- Scaling `LatticeDivisibleHull.liftLatticeAddMonoidHom f (mk m s)` by `s` recovers `f m`. -/
lemma nsmul_liftLatticeAddMonoidHom_mk (f : LatticeAddMonoidHom A D) (m : A) (s : ℕ+) :
    s.val • liftLatticeAddMonoidHom f (mk m s) = f m :=
  DivisibleHull.nsmul_liftAddMonoidHom_mk f.toAddMonoidHom m s

/-- Composing `liftLatticeAddMonoidHom f` with `coeLatticeAddMonoidHom A` recovers `f`. -/
@[simp, grind =] lemma liftLatticeAddMonoidHom_comp_coe (f : LatticeAddMonoidHom A D) :
    (liftLatticeAddMonoidHom f).comp (coeLatticeAddMonoidHom A) = f :=
  LatticeAddMonoidHom.ext fun m ↦ by simpa using nsmul_liftLatticeAddMonoidHom_mk f m 1

/-- If `f : LatticeAddMonoidHom A D` is injective, `liftLatticeAddMonoidHom f` is injective. -/
theorem liftLatticeAddMonoidHom_injective {f : LatticeAddMonoidHom A D}
    (hf : Function.Injective f) : Function.Injective (liftLatticeAddMonoidHom f) := by
  intro x y hxy; induction x with | mk m₁ s₁ => induction y with | mk m₂ s₂ =>
  have h := congrArg ((s₁ * s₂).val • ·) hxy
  have hl : (s₁ * s₂).val • liftLatticeAddMonoidHom f (mk m₁ s₁) = f (s₂.val • m₁) := by
    rw [PNat.mul_coe, mul_comm, mul_smul, nsmul_liftLatticeAddMonoidHom_mk, map_nsmul]
  have hr : (s₁ * s₂).val • liftLatticeAddMonoidHom f (mk m₂ s₂) = f (s₁.val • m₂) := by
    rw [PNat.mul_coe, mul_smul, nsmul_liftLatticeAddMonoidHom_mk, map_nsmul]
  exact mk_eq_mk_iff.mpr (hf (hl.symm.trans (h.trans hr)))

/-- Uniqueness of the `LatticeAddMonoidHom` extension to `LatticeDivisibleHull A`. -/
theorem eq_liftLatticeAddMonoidHom {f : LatticeAddMonoidHom A D}
    {g : LatticeAddMonoidHom (LatticeDivisibleHull A) D}
    (hg : g.comp (coeLatticeAddMonoidHom A) = f) : g = liftLatticeAddMonoidHom f := by
  ext x; induction x with | mk m s =>
  apply nsmul_right_injective s.ne_zero; dsimp only
  have hmk : mk (s.val • m) s = coeLatticeAddMonoidHom A m := by
    rw [coeLatticeAddMonoidHom_apply, mk_eq_mk_iff, PNat.one_coe, one_smul]
  rw [← map_nsmul, nsmul_mk, hmk, nsmul_liftLatticeAddMonoidHom_mk]
  exact DFunLike.congr_fun hg m

/-- Universal property of `LatticeDivisibleHull A` into `ℕ`-divisible commutative $\ell$-groups. -/
theorem existsUnique_latticeAddMonoidHom (f : LatticeAddMonoidHom A D) :
    ∃! g : LatticeAddMonoidHom (LatticeDivisibleHull A) D,
      g.comp (coeLatticeAddMonoidHom A) = f :=
  ⟨liftLatticeAddMonoidHom f, liftLatticeAddMonoidHom_comp_coe f,
    fun _ hg ↦ eq_liftLatticeAddMonoidHom hg⟩

/-- Universal property of `LatticeDivisibleHull A` for injective `LatticeAddMonoidHom`s. -/
theorem existsUnique_injective_latticeAddMonoidHom (f : LatticeAddMonoidHom A D)
    (hf : Function.Injective f) :
    ∃! g : LatticeAddMonoidHom (LatticeDivisibleHull A) D,
      Function.Injective g ∧ g.comp (coeLatticeAddMonoidHom A) = f :=
  ⟨liftLatticeAddMonoidHom f,
    ⟨liftLatticeAddMonoidHom_injective hf, liftLatticeAddMonoidHom_comp_coe f⟩,
    fun _ ⟨_, hg⟩ ↦ eq_liftLatticeAddMonoidHom hg⟩
end UniversalProperty
/-- `coeLatticeAddMonoidHom A u` is a strong order unit iff `u` is a strong order unit of `A`. -/
theorem isStrongOrderUnit_coe_iff {u : A} :
    Order.IsStrongOrderUnit (coeLatticeAddMonoidHom A u) ↔ Order.IsStrongOrderUnit u := by
  rw [Order.isStrongOrderUnit_iff_exists_le, Order.isStrongOrderUnit_iff_exists_le]
  refine ⟨fun ⟨hu0, hub⟩ ↦ ⟨coeLatticeAddMonoidHom_le_iff.mp (by simpa using hu0), fun g ↦ ?_⟩,
    fun ⟨hu0, hub⟩ ↦ ⟨by simpa using coeLatticeAddMonoidHom_le_iff.mpr hu0, fun x ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := hub (coeLatticeAddMonoidHom A g)
    exact ⟨n, coeLatticeAddMonoidHom_le_iff.mp (by simpa [map_nsmul] using hn)⟩
  · induction x with | mk m s =>
    obtain ⟨n, hn⟩ := hub m; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt s.pos)
    refine ⟨n, ?_⟩
    rw [coeLatticeAddMonoidHom_apply, nsmul_mk, mk_le_mk, PNat.one_coe, one_smul]
    calc m ≤ n • u := hn
      _ = 1 • (n • u) := (one_smul ℕ _).symm
      _ ≤ s.val • (n • u) := by
          rw [hk, add_nsmul, one_nsmul]
          exact le_add_of_nonneg_right (nsmul_nonneg (nsmul_nonneg hu0 n) k)

/-- `LatticeDivisibleHull A` is Archimedean iff `A` is Archimedean. -/
theorem isArchimedeanLatticeGroup_iff :
    IsArchimedeanLatticeGroup (LatticeDivisibleHull A) ↔ IsArchimedeanLatticeGroup A := by
  refine ⟨fun hArch ↦ ⟨fun x y hx hy hbound ↦ coeLatticeAddMonoidHom_injective ?_⟩,
    fun hArch ↦ ⟨fun x y hx hy hbound ↦ ?_⟩⟩
  · rw [map_zero]
    exact hArch.eq_zero_of_forall_nsmul_le
      (by simpa using coeLatticeAddMonoidHom_le_iff.mpr hx)
      (by simpa using coeLatticeAddMonoidHom_le_iff.mpr hy)
      fun n ↦ by simpa [map_nsmul] using coeLatticeAddMonoidHom_le_iff.mpr (hbound n)
  · induction x with | mk mx sx => induction y with | mk my sy =>
    have hmx0 : 0 ≤ mx := by simpa using mk_le_mk.mp (show mk 0 1 ≤ mk mx sx by simpa using hx)
    have hmy0 : 0 ≤ my := by simpa using mk_le_mk.mp (show mk 0 1 ≤ mk my sy by simpa using hy)
    have hmx_eq : sy.val • mx = 0 := hArch.eq_zero_of_forall_nsmul_le (nsmul_nonneg hmx0 sy.val)
      (nsmul_nonneg hmy0 sx.val) fun n ↦ by
        have hn := hbound n; rw [nsmul_mk, mk_le_mk] at hn; rwa [smul_comm]
    rw [nsmul_right_injective sy.ne_zero (hmx_eq.trans (smul_zero _).symm), mk_zero]
end LatticeAndUniversalProperty
end LatticeDivisibleHull
end RationalDivisibleHull
