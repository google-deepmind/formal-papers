module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

import PaperLib.GroupTheory.Equations.CommutatorWidth.Basic
import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.VerbalEllipticityProof

/-!
# Verbal Widths and Verbal Ellipticity of Virtually Polycyclic Groups

This module develops finite verbal width (`Group.HasVerbalWidth`, `Group.HasFiniteVerbalWidth`)
and verbal ellipticity (`Group.IsVerballyElliptic`) for arbitrary groups, finiteness of periodic
virtually polycyclic groups (`Group.finite_of_isVirtuallyPolycyclic_of_periodic`), finite index of
Burnside power verbal subgroups in virtually polycyclic groups
(`Group.finiteIndex_verbalSubgroup_exponentWord_of_isVirtuallyPolycyclic`), normal-core exponent
containment (`Group.verbalSubgroup_exponentWord_normalCore_le`), the Segal–Stroud verbal
ellipticity theorem for virtually polycyclic groups
(`Group.segal_isVerballyElliptic_of_isVirtuallyPolycyclic`, proved under standard Lean axioms via
`PaperLib.GroupTheory.Subgroup.SubgroupGrowth.VerbalEllipticityProof`), its consequences for
bounded power representations inside finite-index subgroups
(`Group.exists_finiteIndex_pow_width_le_subgroup`), and base-case and sharpness witnesses on
abelian groups and `FreeGroup ℕ`.

## Main declarations

* `Group.HasVerbalWidth`, `Group.hasVerbalWidth_def`, `Group.hasVerbalWidth_iff`,
  `Group.hasVerbalWidth_iff_exists_fin`, `Group.HasVerbalWidth.mono`,
  `Group.HasVerbalWidth.of_surjective`, `Group.HasFiniteVerbalWidth`,
  `Group.hasFiniteVerbalWidth_def`, `Group.hasFiniteVerbalWidth_iff`,
  `Group.HasFiniteVerbalWidth.of_surjective`, `Group.IsVerballyElliptic`,
  `Group.isVerballyElliptic_def`, `Group.isVerballyElliptic_iff`,
  `Group.IsVerballyElliptic.of_surjective`, `MulEquiv.hasVerbalWidth_iff`,
  `MulEquiv.hasFiniteVerbalWidth_iff`, `MulEquiv.isVerballyElliptic_iff`,
  `Group.SegalVerballyElliptic`.
* `Group.IsVirtuallyPolycyclic.of_surjective`, `Group.finite_of_isPolycyclic_of_periodic`,
  `Group.finite_of_isVirtuallyPolycyclic_of_periodic`,
  `Group.finiteIndex_verbalSubgroup_exponentWord_of_isVirtuallyPolycyclic`,
  `Group.verbalSubgroup_exponentWord_normalCore_le`: proved under standard Lean axioms, virtually
  polycyclic finiteness and
  verbal-power subgroup lemmas.
* `Group.hasVerbalWidth_one_of_commGroup`, `Group.isVerballyElliptic_of_commGroup`,
  `Group.isVerballyElliptic_multiplicative_int`, `Group.isVerballyElliptic_multiplicative_zmod_two`,
  `Group.not_hasFiniteVerbalWidth_commutatorWord_freeGroup_nat`,
  `Group.not_isVerballyElliptic_freeGroup_nat`: proved under standard Lean axioms, positive
  base-case witnesses and
  hypothesis-sharpness counterexamples.
* `Group.segal_isVerballyElliptic_of_isVirtuallyPolycyclic`: Segal–Stroud verbal ellipticity
  theorem for virtually polycyclic groups (proved under standard Lean axioms).
* `Group.segalVerballyElliptic`, `Group.hasFiniteVerbalWidth_of_isVirtuallyPolycyclic`,
  `Group.exists_finiteIndex_pow_width_le_subgroup`: consequences of Segal–Stroud verbal
  ellipticity.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace Group

/-! ### Verbal Width and Verbal Ellipticity Definitions -/

section VerbalWidthDefinitions

private lemma evalWord_one_assign {G : Type*} [Group G] {α : Type*} (w : FreeGroup α) :
    FreeGroup.evalWord w (fun _ : α ↦ (1 : G)) = 1 := by
  have hhom : FreeGroup.lift (fun _ : α ↦ (1 : G)) = (1 : FreeGroup α →* G) := by
    ext a
    simp
  rw [FreeGroup.evalWord_def, hhom, MonoidHom.one_apply]

private lemma list_prod_mem_verbalSubgroup {G : Type*} [Group G] {n : ℕ}
    {w : FreeGroup (Fin n)} {L : List G}
    (hL : ∀ a ∈ L, a ∈ verbalSubgroup G {w}) :
    L.prod ∈ verbalSubgroup G {w} := by
  induction L with
  | nil => exact (verbalSubgroup G {w}).one_mem
  | cons a L ih =>
    rw [List.prod_cons]
    exact (verbalSubgroup G {w}).mul_mem (hL a List.mem_cons_self)
      (ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb))

/-- A word `w : FreeGroup (Fin n)` has verbal width at most `N` in a group `G` if every element of
the verbal subgroup `Group.verbalSubgroup G {w}` is a product of at most `N` evaluations of `w` and
their inverses. -/
def HasVerbalWidth (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) (N : ℕ) : Prop :=
  ∀ x ∈ verbalSubgroup G {w}, ∃ L : List ((Fin n → G) × Bool), L.length ≤ N ∧
    (L.map fun p ↦
      if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod = x

/-- Definitional unfolding of `Group.HasVerbalWidth`. -/
theorem hasVerbalWidth_def (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) (N : ℕ) :
    HasVerbalWidth G w N =
      (∀ x ∈ verbalSubgroup G {w}, ∃ L : List ((Fin n → G) × Bool), L.length ≤ N ∧
        (L.map fun p ↦
          if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod = x) :=
  rfl

/-- Equivalence characterization of `Group.HasVerbalWidth`. -/
@[simp, grind =]
theorem hasVerbalWidth_iff {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {N : ℕ} :
    HasVerbalWidth G w N ↔
      ∀ x ∈ verbalSubgroup G {w}, ∃ L : List ((Fin n → G) × Bool), L.length ≤ N ∧
        (L.map fun p ↦
          if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod = x :=
  Iff.rfl

/-- Monotonicity of `Group.HasVerbalWidth` in the width bound `N`. -/
theorem HasVerbalWidth.mono {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {N M : ℕ}
    (hN : HasVerbalWidth G w N) (hNM : N ≤ M) : HasVerbalWidth G w M := fun x hx ↦
  let ⟨L, hlen, hprod⟩ := hN x hx
  ⟨L, hlen.trans hNM, hprod⟩

/-- Fixed-length `Fin N` product characterization of `Group.HasVerbalWidth G w N`, obtained by
padding shorter lists with the trivial assignment `fun _ ↦ 1` (since `evalWord w (fun _ ↦ 1) = 1`).
-/
theorem hasVerbalWidth_iff_exists_fin {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)}
    {N : ℕ} :
    HasVerbalWidth G w N ↔
      ∀ x ∈ verbalSubgroup G {w}, ∃ (g : Fin N → Fin n → G) (ε : Fin N → Bool),
        (List.ofFn fun i : Fin N ↦
          if ε i then FreeGroup.evalWord w (g i) else (FreeGroup.evalWord w (g i))⁻¹).prod =
          x := by
  constructor
  · intro h x hx
    obtain ⟨L, hlen, hprod⟩ := h x hx
    let pad : List ((Fin n → G) × Bool) := List.replicate (N - L.length) (fun _ ↦ 1, true)
    let L' : List ((Fin n → G) × Bool) := L ++ pad
    have hlen' : L'.length = N := by simp [L', pad]; omega
    let g : Fin N → Fin n → G := fun i ↦ (L'[i.val]'(by omega)).1
    let ε : Fin N → Bool := fun i ↦ (L'[i.val]'(by omega)).2
    have hpad_prod : (pad.map fun p ↦
        if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod = 1 := by
      simp [pad, evalWord_one_assign]
    have hofFn : List.ofFn (fun i : Fin N ↦
          if ε i then FreeGroup.evalWord w (g i) else (FreeGroup.evalWord w (g i))⁻¹) =
        L'.map fun p ↦
          if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹ := by
      refine List.ext_getElem (by simp [hlen']) fun i hi₁ hi₂ ↦ ?_
      simp [g, ε]
    refine ⟨g, ε, ?_⟩
    rw [hofFn, List.map_append, List.prod_append, hpad_prod, mul_one, hprod]
  · intro h x hx
    obtain ⟨g, ε, hprod⟩ := h x hx
    refine ⟨List.ofFn fun i : Fin N ↦ (g i, ε i), by simp, ?_⟩
    rw [List.map_ofFn]
    exact hprod

/-- Verbal width at most `N` is preserved under surjective homomorphisms. -/
theorem HasVerbalWidth.of_surjective {G H : Type*} [Group G] [Group H] {n : ℕ}
    {w : FreeGroup (Fin n)} {N : ℕ} (hG : HasVerbalWidth G w N) (φ : G →* H)
    (hφ : Function.Surjective φ) : HasVerbalWidth H w N := by
  intro y hy
  rw [← map_verbalSubgroup_of_surjective φ hφ {w}, Subgroup.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨L, hlen, hprod⟩ := hG x hx
  refine ⟨L.map fun p ↦ (φ ∘ p.1, p.2), by simpa using hlen, ?_⟩
  rw [← hprod, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  cases hp : p.2 <;> simp [hp, FreeGroup.map_evalWord]

/-- A word `w : FreeGroup (Fin n)` has finite verbal width in `G` if there exists `N : ℕ` with
`Group.HasVerbalWidth G w N`. -/
def HasFiniteVerbalWidth (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) : Prop :=
  ∃ N : ℕ, HasVerbalWidth G w N

/-- Definitional unfolding of `Group.HasFiniteVerbalWidth`. -/
theorem hasFiniteVerbalWidth_def (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) :
    HasFiniteVerbalWidth G w = (∃ N : ℕ, HasVerbalWidth G w N) :=
  rfl

/-- Equivalence characterization of `Group.HasFiniteVerbalWidth`. -/
@[simp, grind =]
theorem hasFiniteVerbalWidth_iff {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} :
    HasFiniteVerbalWidth G w ↔ ∃ N : ℕ, HasVerbalWidth G w N :=
  Iff.rfl

/-- Finite verbal width is preserved under surjective homomorphisms. -/
theorem HasFiniteVerbalWidth.of_surjective {G H : Type*} [Group G] [Group H] {n : ℕ}
    {w : FreeGroup (Fin n)} (hG : HasFiniteVerbalWidth G w) (φ : G →* H)
    (hφ : Function.Surjective φ) : HasFiniteVerbalWidth H w :=
  let ⟨N, hN⟩ := hG
  ⟨N, hN.of_surjective φ hφ⟩

/-- A group `G` is verbally elliptic if every finite-variable word `w : FreeGroup (Fin n)` has
finite verbal width in `G`. -/
def IsVerballyElliptic (G : Type*) [Group G] : Prop :=
  ∀ n : ℕ, ∀ w : FreeGroup (Fin n), HasFiniteVerbalWidth G w

/-- Definitional unfolding of `Group.IsVerballyElliptic`. -/
theorem isVerballyElliptic_def (G : Type*) [Group G] :
    IsVerballyElliptic G = (∀ n : ℕ, ∀ w : FreeGroup (Fin n), HasFiniteVerbalWidth G w) :=
  rfl

/-- Equivalence characterization of `Group.IsVerballyElliptic`. -/
@[simp, grind =]
theorem isVerballyElliptic_iff {G : Type*} [Group G] :
    IsVerballyElliptic G ↔ ∀ n : ℕ, ∀ w : FreeGroup (Fin n), HasFiniteVerbalWidth G w :=
  Iff.rfl

/-- Verbal ellipticity is preserved under surjective homomorphisms. -/
theorem IsVerballyElliptic.of_surjective {G H : Type*} [Group G] [Group H]
    (hG : IsVerballyElliptic G) (φ : G →* H) (hφ : Function.Surjective φ) :
    IsVerballyElliptic H := fun n w ↦ (hG n w).of_surjective φ hφ

/-- Multiplicatively isomorphic groups have the same verbal widths. -/
theorem _root_.MulEquiv.hasVerbalWidth_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {n : ℕ} {w : FreeGroup (Fin n)} {N : ℕ} :
    HasVerbalWidth G w N ↔ HasVerbalWidth H w N :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Multiplicatively isomorphic groups have finite verbal width for the same words. -/
theorem _root_.MulEquiv.hasFiniteVerbalWidth_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {n : ℕ} {w : FreeGroup (Fin n)} :
    HasFiniteVerbalWidth G w ↔ HasFiniteVerbalWidth H w :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Verbal ellipticity is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isVerballyElliptic_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsVerballyElliptic G ↔ IsVerballyElliptic H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Predicate asserting Segal–Stroud verbal ellipticity across universe `u`: every virtually
polycyclic group in `Type u` is verbally elliptic. -/
def SegalVerballyElliptic.{u} : Prop :=
  ∀ (G : Type u) [Group G], IsVirtuallyPolycyclic G → IsVerballyElliptic G

/-- Definitional unfolding of `Group.SegalVerballyElliptic`. -/
theorem segalVerballyElliptic_def.{u} :
    SegalVerballyElliptic.{u} =
      (∀ (G : Type u) [Group G], IsVirtuallyPolycyclic G → IsVerballyElliptic G) :=
  rfl

end VerbalWidthDefinitions

/-! ### standard Lean axioms Periodic Virtually Polycyclic Finiteness and Verbal Exponent
Subgroups -/

section PeriodicAndExponentSubgroups

/-- Every surjective homomorphic image of a virtually polycyclic group is virtually polycyclic. -/
theorem IsVirtuallyPolycyclic.of_surjective {G Q : Type*} [Group G] [Group Q]
    [IsVirtuallyPolycyclic G] (f : G →* Q) (hf : Function.Surjective f) :
    IsVirtuallyPolycyclic Q := by
  obtain ⟨H, hH_fi, hH_poly⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  have : H.FiniteIndex := hH_fi
  have : IsPolycyclic H := hH_poly
  have hmap_fi : (H.map f).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective H hf
  have hmap_poly : IsPolycyclic (H.map f) :=
    IsPolycyclic.of_surjective (f.subgroupMap H) (f.subgroupMap_surjective H)
  exact ⟨⟨H.map f, hmap_fi, hmap_poly⟩⟩

private lemma finite_of_isCyclic_of_periodic {Q : Type*} [Group Q] [IsCyclic Q]
    (htor : ∀ q : Q, IsOfFinOrder q) : Finite Q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have hpos : 0 < orderOf g := (htor g).orderOf_pos
  let f : Fin (orderOf g) → Q := fun k ↦ g ^ k.val
  have hf : Function.Surjective f := fun q ↦ by
    obtain ⟨m, rfl⟩ := hg q
    have hrem_nonneg : 0 ≤ m % (orderOf g : ℤ) :=
      Int.emod_nonneg m (Int.natCast_ne_zero.mpr hpos.ne')
    have hrem_lt : (m % (orderOf g : ℤ)).toNat < orderOf g := by
      have hlt : m % (orderOf g : ℤ) < (orderOf g : ℤ) :=
        Int.emod_lt_of_pos m (Int.natCast_pos.mpr hpos)
      omega
    refine ⟨⟨(m % (orderOf g : ℤ)).toNat, hrem_lt⟩, ?_⟩
    dsimp only [f]
    rw [← zpow_natCast, Int.toNat_of_nonneg hrem_nonneg, zpow_mod_orderOf]
  exact Finite.of_surjective f hf

/-- Every periodic polycyclic group is finite. -/
theorem finite_of_isPolycyclic_of_periodic (G : Type*) [Group G] [IsPolycyclic G]
    (htor : ∀ g : G, IsOfFinOrder g) : Finite G := by
  obtain ⟨r, S, hS⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
  have hstep : ∀ j : Fin (r + 1), Finite ↥(S j) := fun j ↦ by
    refine Fin.induction ?_ ?_ j
    · have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
      infer_instance
    · intro i ih
      let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have : K.Normal := hS.normal_subgroupOf i
      have : IsCyclic (↥(S i.succ) ⧸ K) := hS.isCyclic_quotient i
      let eK : ↥K ≃* ↥(S i.castSucc) := Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i)
      have hfinK : Finite ↥K := Finite.of_equiv ↥(S i.castSucc) eK.symm.toEquiv
      have htorQ : ∀ q : ↥(S i.succ) ⧸ K, IsOfFinOrder q := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have hx : IsOfFinOrder x := Submonoid.isOfFinOrder_coe.mp (htor x.val)
        exact (QuotientGroup.mk' K).isOfFinOrder hx
      have hfinQ : Finite (↥(S i.succ) ⧸ K) := finite_of_isCyclic_of_periodic htorQ
      exact Finite.of_equiv ((↥(S i.succ) ⧸ K) × ↥K)
        Subgroup.groupEquivQuotientProdSubgroup.symm
  let eTop : ↥(S (Fin.last r)) ≃* G :=
    (MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv
  exact Finite.of_equiv ↥(S (Fin.last r)) eTop.toEquiv

/-- Every periodic virtually polycyclic group is finite. -/
theorem finite_of_isVirtuallyPolycyclic_of_periodic (G : Type*) [Group G]
    [IsVirtuallyPolycyclic G] (htor : ∀ g : G, IsOfFinOrder g) : Finite G := by
  obtain ⟨H, hH_fi, hH_poly⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  have : H.FiniteIndex := hH_fi
  have : IsPolycyclic H := hH_poly
  have hfinH : Finite H := finite_of_isPolycyclic_of_periodic H fun h ↦
    Submonoid.isOfFinOrder_coe.mp (htor h.val)
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv ((G ⧸ H) × H) Subgroup.groupEquivQuotientProdSubgroup.symm

/-- For any virtually polycyclic group `G` and exponent `1 ≤ s`, the Burnside exponent verbal
subgroup `Group.verbalSubgroup G {FreeGroup.exponentWord s}` is normal and of finite index in `G`.
-/
theorem finiteIndex_verbalSubgroup_exponentWord_of_isVirtuallyPolycyclic (G : Type*) [Group G]
    [IsVirtuallyPolycyclic G] {s : ℕ} (hs : 1 ≤ s) :
    (verbalSubgroup G {FreeGroup.exponentWord s}).Normal ∧
      (verbalSubgroup G {FreeGroup.exponentWord s}).FiniteIndex := by
  let K := verbalSubgroup G {FreeGroup.exponentWord s}
  have hnorm : K.Normal := inferInstance
  have : IsVirtuallyPolycyclic (G ⧸ K) :=
    IsVirtuallyPolycyclic.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  have hsat : SatisfiesIdentity (G ⧸ K) (FreeGroup.exponentWord s) :=
    satisfiesIdentitySet_quotient_verbalSubgroup G {FreeGroup.exponentWord s} _
      (Set.mem_singleton _)
  have hpow : ∀ q : G ⧸ K, q ^ s = 1 :=
    (satisfiesIdentity_exponentWord_iff s).mp hsat
  have htor : ∀ q : G ⧸ K, IsOfFinOrder q := fun q ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs, hpow q⟩
  have hfinQ : Finite (G ⧸ K) := finite_of_isVirtuallyPolycyclic_of_periodic (G ⧸ K) htor
  exact ⟨hnorm, Subgroup.finiteIndex_of_finite_quotient⟩

/-- For any finite-index subgroup `H ≤ G`, `1 ≤ H.normalCore.index` and the verbal subgroup
generated by `FreeGroup.exponentWord H.normalCore.index` is contained in `H`. -/
theorem verbalSubgroup_exponentWord_normalCore_le {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] :
    1 ≤ H.normalCore.index ∧
      verbalSubgroup G {FreeGroup.exponentWord H.normalCore.index} ≤ H := by
  have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
  refine ⟨Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero, ?_⟩
  have hsat : SatisfiesIdentitySet (G ⧸ H.normalCore)
      {FreeGroup.exponentWord H.normalCore.index} := by
    rw [satisfiesIdentitySet_iff, Set.forall_mem_singleton, satisfiesIdentity_exponentWord_iff]
    intro q
    rw [H.normalCore.index_eq_card]
    exact pow_card_eq_one'
  exact ((satisfiesIdentitySet_quotient_iff _).mp hsat).trans (Subgroup.normalCore_le H)

end PeriodicAndExponentSubgroups

/-! ### standard Lean axioms Positive Base-Case Witnesses and Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Every word `w : FreeGroup (Fin n)` has verbal width at most `1` in any commutative group `G`,
because `g ↦ FreeGroup.evalWord w g` is a group homomorphism `(Fin n → G) →* G`. -/
theorem hasVerbalWidth_one_of_commGroup (G : Type*) [CommGroup G] {n : ℕ}
    (w : FreeGroup (Fin n)) : HasVerbalWidth G w 1 := by
  let Ψ : FreeGroup (Fin n) →* ((Fin n → G) →* G) :=
    FreeGroup.lift fun i ↦ Pi.evalMonoidHom (fun _ : Fin n ↦ G) i
  have heval : ∀ (u : FreeGroup (Fin n)) (g : Fin n → G),
      (Ψ u) g = FreeGroup.evalWord u g := fun u g ↦ by
    let ev : FreeGroup (Fin n) →* G :=
      { toFun := fun v ↦ (Ψ v) g
        map_one' := by simp
        map_mul' := fun v₁ v₂ ↦ by simp }
    have heq : ev = FreeGroup.lift g := by
      ext i
      simp [ev, Ψ]
    exact (DFunLike.congr_fun heq u).trans (FreeGroup.evalWord_def u g).symm
  have hle : verbalSubgroup G {w} ≤ (Ψ w).range := by
    rw [verbalSubgroup_def]
    refine Subgroup.normalClosure_le_normal ?_
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, g, rfl⟩
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨g, heval w g⟩
  intro x hx
  obtain ⟨g, hg⟩ := hle hx
  refine ⟨[(g, true)], by simp, ?_⟩
  simp [← heval w g, hg]

/-- Base case (under standard Lean axioms): every commutative group is verbally elliptic (with width
`1` for every
word). -/
theorem isVerballyElliptic_of_commGroup (G : Type*) [CommGroup G] : IsVerballyElliptic G :=
  fun _ w ↦ ⟨1, hasVerbalWidth_one_of_commGroup G w⟩

/-- Positive `[Nontrivial]` witness under standard Lean axioms: `Multiplicative ℤ` is verbally
elliptic. -/
theorem isVerballyElliptic_multiplicative_int : IsVerballyElliptic (Multiplicative ℤ) :=
  isVerballyElliptic_of_commGroup (Multiplicative ℤ)

/-- Positive `[Nontrivial]` witness under standard Lean axioms: `Multiplicative (ZMod 2)` is
verbally elliptic. -/
theorem isVerballyElliptic_multiplicative_zmod_two :
    IsVerballyElliptic (Multiplicative (ZMod 2)) :=
  isVerballyElliptic_of_commGroup (Multiplicative (ZMod 2))

private lemma not_hasVerbalWidth_commutatorWord_freeGroup_nat (N : ℕ) :
    ¬ HasVerbalWidth (FreeGroup ℕ) FreeGroup.commutatorWord N := by
  intro hN
  let g := N + 1
  let encode : Fin g × Bool → ℕ := fun p ↦ 2 * p.1.val + cond p.2 1 0
  let ι : FreeGroup (Fin g × Bool) →* FreeGroup ℕ := FreeGroup.lift (FreeGroup.of ∘ encode)
  let π : FreeGroup ℕ →* FreeGroup (Fin g × Bool) := FreeGroup.lift fun k ↦
    if hk : k < 2 * g then FreeGroup.of (⟨k / 2, by omega⟩, decide (k % 2 = 1)) else 1
  have hcomp : π.comp ι = MonoidHom.id (FreeGroup (Fin g × Bool)) := by
    ext ⟨⟨i, hi⟩, b⟩
    change π (ι (FreeGroup.of (⟨i, hi⟩, b))) = FreeGroup.of (⟨i, hi⟩, b)
    simp only [ι, π, Function.comp_apply, FreeGroup.lift_apply_of]
    cases b
    · have hlt : encode (⟨i, hi⟩, false) < 2 * g := by simp [encode]; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [encode, Bool.cond_false, add_zero]
      exact congrArg FreeGroup.of (Prod.ext (Fin.ext (show 2 * i / 2 = i by omega)) (by simp))
    · have hlt : encode (⟨i, hi⟩, true) < 2 * g := by simp [encode]; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [encode, Bool.cond_true]
      exact congrArg FreeGroup.of
        (Prod.ext (Fin.ext (show (2 * i + 1) / 2 = i by omega)) (by simp [Nat.add_mod]))
  let W : FreeGroup (Fin g × Bool) := FreeGroup.surfaceCommutatorWord g
  have hW_comm : W ∈ commutator (FreeGroup (Fin g × Bool)) :=
    FreeGroup.surfaceCommutatorWord_mem_commutator g
  have hιW_mem : ι W ∈ verbalSubgroup (FreeGroup ℕ) {FreeGroup.commutatorWord} := by
    have hle : commutator (FreeGroup (Fin g × Bool)) ≤
        (verbalSubgroup (FreeGroup ℕ) {FreeGroup.commutatorWord}).comap ι := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      have hmem := evalWord_mem_verbalSubgroup (Set.mem_singleton FreeGroup.commutatorWord)
        (Fin.cases (ι a) fun _ ↦ ι b)
      rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement] at hmem
      change ⁅ι a, ι b⁆ ∈ verbalSubgroup (FreeGroup ℕ) {FreeGroup.commutatorWord} at hmem
      rwa [← map_commutatorElement] at hmem
    exact hle hW_comm
  obtain ⟨L, hlen, hprod⟩ := hN (ι W) hιW_mem
  let L' : List (FreeGroup (Fin g × Bool) × FreeGroup (Fin g × Bool)) :=
    L.map fun p ↦
      if p.2 then (π (p.1 0), π (p.1 1)) else (π (p.1 1), π (p.1 0))
  have hprod_W : (L'.map fun q ↦ ⁅q.1, q.2⁆).prod = W := by
    have hπW : π (ι W) = W := DFunLike.congr_fun hcomp W
    rw [← hπW, ← hprod, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    cases hp : p.2
    · simp only [Function.comp_apply, hp, Bool.false_eq_true, ↓reduceIte,
        FreeGroup.evalWord_commutatorWord, map_mul, map_inv, commutatorElement_def]
      group
    · simp only [Function.comp_apply, hp, ↓reduceIte,
        FreeGroup.evalWord_commutatorWord, map_mul, map_inv, commutatorElement_def]
  have his : IsProdOfCommutators W L'.length := ⟨L', rfl, hprod_W⟩
  have hle : elemCommutatorLength W ≤ L'.length :=
    elemCommutatorLength_le_of_isProdOfCommutators his
  rw [FreeGroup.commutatorLength_surfaceCommutatorWord] at hle
  have hL'_len : L'.length = L.length := by simp [L']
  omega

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: in `FreeGroup ℕ`,
`FreeGroup.commutatorWord`
does not have finite verbal width, because the genus-`g` surface commutator words have commutator
length `g`. -/
theorem not_hasFiniteVerbalWidth_commutatorWord_freeGroup_nat :
    ¬ HasFiniteVerbalWidth (FreeGroup ℕ) FreeGroup.commutatorWord := fun ⟨N, hN⟩ ↦
  not_hasVerbalWidth_commutatorWord_freeGroup_nat N hN

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (showing
`IsVirtuallyPolycyclic` cannot be dropped
from Segal's verbal ellipticity theorem): `FreeGroup ℕ` is not verbally elliptic. -/
theorem not_isVerballyElliptic_freeGroup_nat : ¬ IsVerballyElliptic (FreeGroup ℕ) := fun h ↦
  not_hasFiniteVerbalWidth_commutatorWord_freeGroup_nat (h 2 FreeGroup.commutatorWord)

end BaseCasesAndSharpness

/-! ### Segal–Stroud Verbal Ellipticity Theorem and Corollaries -/

section SegalTheoremAndCorollaries

/-- **Segal–Stroud Verbal Ellipticity Theorem** (Stroud 1966; Segal, *Words: Notes on Verbal Width
in Groups*, LMS Lecture Note Series 361, Cambridge Univ. Press, 2009, Prop. 1.2.4 & Ch. 4): every
virtually polycyclic group `G` in universe `u` is verbally elliptic (`Group.IsVerballyElliptic G`).
Proved completely under standard Lean axioms. -/
theorem segal_isVerballyElliptic_of_isVirtuallyPolycyclic.{u} (G : Type u) [Group G]
    [IsVirtuallyPolycyclic G] : IsVerballyElliptic G :=
  fun _ w ↦ PaperLib.exists_verbalWidth_of_isVirtuallyPolycyclic.{u} G w

/-- Universe-polymorphic packaged form of `Group.SegalVerballyElliptic`. -/
theorem segalVerballyElliptic.{u} : SegalVerballyElliptic.{u} :=
  fun G _ _ ↦ segal_isVerballyElliptic_of_isVirtuallyPolycyclic.{u} G

/-- Every word `w : FreeGroup (Fin n)` has finite verbal width in any virtually polycyclic group
`G`. -/
theorem hasFiniteVerbalWidth_of_isVirtuallyPolycyclic {G : Type*} [Group G]
    [IsVirtuallyPolycyclic G] {n : ℕ} (w : FreeGroup (Fin n)) : HasFiniteVerbalWidth G w :=
  segal_isVerballyElliptic_of_isVirtuallyPolycyclic G n w

/-- Inside any virtually polycyclic group `G`, every finite-index subgroup `H ≤ G` contains the
finite-index normal verbal subgroup `K := Group.verbalSubgroup G {FreeGroup.exponentWord
H.normalCore.index}`, and there exists a uniform bound `N : ℕ` such that `x ∈ K` if and only if
`x` is a product of `N` `H.normalCore.index`-th powers in `G`. -/
theorem exists_finiteIndex_pow_width_le_subgroup {G : Type*} [Group G] [IsVirtuallyPolycyclic G]
    (H : Subgroup G) [H.FiniteIndex] :
    let K := verbalSubgroup G {FreeGroup.exponentWord H.normalCore.index}
    K ≤ H ∧ K.FiniteIndex ∧
      ∃ N : ℕ, ∀ x : G, x ∈ K ↔
        ∃ y : Fin N → G, x = (List.ofFn fun i : Fin N ↦ y i ^ H.normalCore.index).prod := by
  intro K
  obtain ⟨ht, hKH⟩ := verbalSubgroup_exponentWord_normalCore_le H
  have ⟨_, hK_fi⟩ := finiteIndex_verbalSubgroup_exponentWord_of_isVirtuallyPolycyclic G ht
  obtain ⟨N, hN⟩ :=
    hasFiniteVerbalWidth_of_isVirtuallyPolycyclic (G := G)
      (FreeGroup.exponentWord H.normalCore.index)
  refine ⟨hKH, hK_fi, N, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨g, ε, hprod⟩ := hasVerbalWidth_iff_exists_fin.mp hN x hx
    refine ⟨fun i ↦ if ε i then g i 0 else (g i 0)⁻¹, ?_⟩
    rw [← hprod]
    congr 1
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    cases hε : ε i <;> simp [hε, inv_pow]
  · rintro ⟨y, rfl⟩
    refine list_prod_mem_verbalSubgroup fun a ha ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simpa using evalWord_mem_verbalSubgroup
      (Set.mem_singleton (FreeGroup.exponentWord H.normalCore.index)) (fun _ ↦ y i)

end SegalTheoremAndCorollaries

end Group

end
