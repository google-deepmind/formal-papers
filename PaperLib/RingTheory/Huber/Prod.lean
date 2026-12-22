module

public import TauCeti.RingTheory.Huber.AdicHom.Basic
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Prod
public import TauCeti.RingTheory.Huber.Reduction

import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Direct Products of Adic Topologies, Huber Rings, Adic Homomorphisms, and Huber Pairs

This module extends `TauCeti.RingTheory.Huber.Prod` from products of Tate rings and power-bounded
subrings to the full direct-product theory of adic topologies, pairs of definition, general Huber
rings, adic ring homomorphisms, rings of integral elements, Huber pairs, and canonical reductions.

## Main declarations

* `Ideal.prod_mul_prod`, `Ideal.prod_pow`, `Ideal.radical_prod`, `Ideal.FG.prod`,
  `Ideal.fg_prod_iff`, `Ideal.map_ringHomProd`, `Ideal.map_prodMap`, `Ideal.quotientProdEquiv`:
  multiplicativity, powers, radicals, finite generation, homomorphic extension, and quotient ring
  isomorphisms `((R × S) ⧸ I.prod J) ≃+* (R ⧸ I) × (S ⧸ J)` for product ideals.
* `IsAdic.prod`, `isAdic_prod_iff`, `Ideal.adicTopology_prod`: componentwise characterization of
  `(I.prod J)`-adic topologies on `R × S` equipped with the product topology.
* `TauCeti.Huber.PairOfDefinition.prod`, `TauCeti.Huber.PairOfDefinition.prod_def`,
  `TauCeti.Huber.PairOfDefinition.prod_ringOfDefinition`,
  `TauCeti.Huber.PairOfDefinition.prod_idealOfDefinition`,
  `TauCeti.Huber.PairOfDefinition.prod_idealImage`,
  `TauCeti.Huber.PairOfDefinition.coe_prod_idealImage`,
  `TauCeti.Huber.PairOfDefinition.prod_extendedIdealOfDefinition`: product pairs of definition
  `P.prod Q` on `A × B` and their basic open subgroup filtrations and extended ideals.
* `TauCeti.Huber.IsHuberRing.instProd`, `TauCeti.Huber.isHuberRing_prod_iff`,
  `TauCeti.Huber.isTateRing_prod_iff`: two-way componentwise characterizations of Huber rings and
  Tate rings on `A × B`.
* `TauCeti.Huber.IsAdicHom.fst`, `TauCeti.Huber.IsAdicHom.snd`, `TauCeti.Huber.IsAdicHom.prod`,
  `TauCeti.Huber.isAdicHom_prod_iff`, `TauCeti.Huber.IsAdicHom.prodMap`,
  `TauCeti.Huber.isAdicHom_prodMap_iff`: adicness of coordinate projections, paired ring
  homomorphisms `f.prod g`, and product ring homomorphisms `f.prodMap g`.
* `Subring.isIntegrallyClosedIn_prod_iff`, `Subring.isIntegrallyClosedIn_prod`,
  `TauCeti.Huber.IsRingOfIntegralElements.prod`,
  `TauCeti.Huber.isRingOfIntegralElements_prod_iff`: componentwise integral closedness and rings of
  integral elements in product rings.
* `TauCeti.Huber.Pair.prod`, `TauCeti.Huber.Pair.Hom.fst`, `TauCeti.Huber.Pair.Hom.snd`,
  `TauCeti.Huber.Pair.Hom.prod`, `TauCeti.Huber.Pair.Hom.prod_unique`,
  `TauCeti.Huber.Pair.Hom.prodEquiv`: categorical binary products of Huber pairs and their
  universal hom-set equivalence.
* `TauCeti.Huber.map_powerBoundedSubringProdEquiv_topologicallyNilpotentIdeal`,
  `TauCeti.Huber.canonicalReductionProdEquiv`: transport of topologically nilpotent ideals along
  `(A × B)° ≃+* A° × B°` and the induced ring isomorphism of canonical reductions
  `CanonicalReduction (A × B) ≃+* CanonicalReduction A × CanonicalReduction B`.
* `TauCeti.Huber.not_isTateRing_padicInt_prod_padicInt`,
  `TauCeti.Huber.not_isTateRing_padic_prod_padicInt`,
  `TauCeti.Huber.isHuberRing_padicInt_two_prod_three`,
  `TauCeti.Huber.isHuberRing_padic_two_prod_padicInt_three`,
  `TauCeti.Huber.isTateRing_padic_two_prod_three`: nontrivial `p`-adic product witnesses separating
  `IsHuberRing (A × B)` from `IsTateRing (A × B)`.

## References

* Violeta Leoreanu-Fotea, Ece Yetkin Celikel, Tarik Arabaci, Unsal Tekir, *Quasi sdf-absorbing
  ideals in commutative rings*, arXiv:2605.05279 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

/-! ### Multiplicativity, powers, radicals, finite generation, and quotients of product ideals -/

namespace Ideal

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Multiplication of product ideals in `R × S` is computed coordinatewise:
`(I₁ × J₁) * (I₂ × J₂) = (I₁ * I₂) × (J₁ * J₂)`. -/
theorem prod_mul_prod (I₁ I₂ : Ideal R) (J₁ J₂ : Ideal S) :
    I₁.prod J₁ * I₂.prod J₂ = (I₁ * I₂).prod (J₁ * J₂) := by
  refine le_antisymm (Ideal.mul_le.mpr fun x hx y hy ↦
    ⟨Ideal.mul_mem_mul (mem_prod _ _ |>.mp hx).1 (mem_prod _ _ |>.mp hy).1,
      Ideal.mul_mem_mul (mem_prod _ _ |>.mp hx).2 (mem_prod _ _ |>.mp hy).2⟩) ?_
  rintro ⟨r, s⟩ hp
  obtain ⟨hr, hs⟩ := (mem_prod _ _).mp hp
  have hdecomp : ((r, s) : R × S) = (r, 0) + (0, s) := by ext <;> simp
  rw [hdecomp]
  refine add_mem ?_ ?_
  · refine Submodule.mul_induction_on
      (C := fun x ↦ ((x, (0 : S)) : R × S) ∈ I₁.prod J₁ * I₂.prod J₂) hr
      (fun a₁ ha₁ a₂ ha₂ ↦ ?_) fun x y hx hy ↦ ?_
    · have hmul : ((a₁ * a₂, (0 : S)) : R × S) = (a₁, 0) * (a₂, 0) := by ext <;> simp
      rw [hmul]
      exact Ideal.mul_mem_mul ⟨ha₁, J₁.zero_mem⟩ ⟨ha₂, J₂.zero_mem⟩
    · have hadd : ((x + y, (0 : S)) : R × S) = (x, 0) + (y, 0) := by ext <;> simp
      rw [hadd]
      exact add_mem hx hy
  · refine Submodule.mul_induction_on
      (C := fun y ↦ (((0 : R), y) : R × S) ∈ I₁.prod J₁ * I₂.prod J₂) hs
      (fun b₁ hb₁ b₂ hb₂ ↦ ?_) fun x y hx hy ↦ ?_
    · have hmul : (((0 : R), b₁ * b₂) : R × S) = (0, b₁) * (0, b₂) := by ext <;> simp
      rw [hmul]
      exact Ideal.mul_mem_mul ⟨I₁.zero_mem, hb₁⟩ ⟨I₂.zero_mem, hb₂⟩
    · have hadd : (((0 : R), x + y) : R × S) = (0, x) + (0, y) := by ext <;> simp
      rw [hadd]
      exact add_mem hx hy

private theorem fg_prod_bot {I : Ideal R} (hI : I.FG) : (I.prod (⊥ : Ideal S)).FG := by
  classical
  obtain ⟨G, rfl⟩ := hI
  let G₀ : Finset (R × S) := G.image fun r ↦ (r, (0 : S))
  refine ⟨G₀, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (mem_prod _ _).mpr ⟨Ideal.subset_span hr, rfl⟩
  · rintro ⟨r, s⟩ hp
    obtain ⟨hr, hs⟩ := (mem_prod _ _).mp hp
    rw [Submodule.mem_bot] at hs
    subst hs
    refine Submodule.span_induction
      (p := fun x _ ↦ ((x, (0 : S)) : R × S) ∈ Ideal.span (G₀ : Set (R × S)))
      (fun a ha ↦ Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
      (zero_mem _)
      (fun a b _ _ ha hb ↦ by
        have hadd : ((a + b, (0 : S)) : R × S) = (a, 0) + (b, 0) := by ext <;> simp
        rw [hadd]; exact add_mem ha hb)
      (fun c a _ ha ↦ by
        have hsmul : ((c • a, (0 : S)) : R × S) = (c, 0) * (a, 0) := by ext <;> simp
        rw [hsmul]; exact Ideal.mul_mem_left _ (c, 0) ha) hr

/-- The product of two finitely generated ideals in `R × S` is finitely generated. -/
theorem FG.prod {I : Ideal R} {J : Ideal S} (hI : I.FG) (hJ : J.FG) : (I.prod J).FG := by
  have hsup : I.prod (⊥ : Ideal S) ⊔
      Ideal.map (RingEquiv.prodComm : S × R ≃+* R × S).toRingHom
        (J.prod (⊥ : Ideal R)) =
      I.prod J := by
    rw [map_swap_prod]
    refine le_antisymm (sup_le (prod_mono le_rfl bot_le) (prod_mono bot_le le_rfl)) ?_
    rintro ⟨r, s⟩ hp
    obtain ⟨hr, hs⟩ := (mem_prod _ _).mp hp
    have hdecomp : ((r, s) : R × S) = (r, 0) + (0, s) := by ext <;> simp
    rw [hdecomp]
    exact add_mem (Submodule.mem_sup_left ((mem_prod _ _).mpr ⟨hr, rfl⟩))
      (Submodule.mem_sup_right ((mem_prod _ _).mpr ⟨rfl, hs⟩))
  rw [← hsup]
  exact Submodule.FG.sup (fg_prod_bot hI) ((fg_prod_bot hJ).map _)

/-- A product ideal `I × J` in `R × S` is finitely generated if and only if both `I` and `J` are
finitely generated. -/
@[simp, grind =]
theorem fg_prod_iff {I : Ideal R} {J : Ideal S} : (I.prod J).FG ↔ I.FG ∧ J.FG := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hI, hJ⟩ ↦ hI.prod hJ⟩
  · simpa only [map_fst_prod] using h.map (RingHom.fst R S)
  · simpa only [map_snd_prod] using h.map (RingHom.snd R S)

end Semiring

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Powers of a product ideal in `R × S` are computed coordinatewise:
`(I × J) ^ n = (I ^ n) × (J ^ n)` for every `n : ℕ`. -/
@[simp, grind =]
theorem prod_pow (I : Ideal R) (J : Ideal S) (n : ℕ) :
    I.prod J ^ n = (I ^ n).prod (J ^ n) := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, prod_mul_prod]

/-- Extending an ideal along a paired ring homomorphism `f.prod g : T →+* R × S` produces the
product of the two coordinate extensions `(K.map f).prod (K.map g)`. -/
@[simp, grind =]
theorem map_ringHomProd {T : Type*} [CommSemiring T] (f : T →+* R) (g : T →+* S) (K : Ideal T) :
    K.map (f.prod g) = (K.map f).prod (K.map g) := by
  conv_lhs => rw [ideal_prod_eq (K.map (f.prod g))]
  rw [Ideal.map_map, Ideal.map_map, RingHom.fst_comp_prod, RingHom.snd_comp_prod]

/-- Extending a product ideal `I.prod J` along a product ring homomorphism `f.prodMap g` produces
`(I.map f).prod (J.map g)`. -/
@[simp, grind =]
theorem map_prodMap {R' S' : Type*} [CommSemiring R'] [CommSemiring S'] (f : R →+* R')
    (g : S →+* S') (I : Ideal R) (J : Ideal S) :
    (I.prod J).map (f.prodMap g) = (I.map f).prod (J.map g) := by
  rw [RingHom.prodMap_def, map_ringHomProd, ← Ideal.map_map, ← Ideal.map_map, map_fst_prod,
    map_snd_prod]

/-- The radical of a product ideal in `R × S` is the product of the radicals:
`(I × J).radical = I.radical × J.radical`. -/
@[simp, grind =]
theorem radical_prod (I : Ideal R) (J : Ideal S) :
    (I.prod J).radical = I.radical.prod J.radical := by
  ext ⟨r, s⟩
  simp only [mem_prod, mem_radical_iff, Prod.pow_mk]
  refine ⟨fun ⟨n, hr, hs⟩ ↦ ⟨⟨n, hr⟩, ⟨n, hs⟩⟩, fun ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ ↦ ⟨max m k, ?_, ?_⟩⟩
  · rw [← Nat.sub_add_cancel (le_max_left m k), pow_add]
    exact Ideal.mul_mem_left _ _ hm
  · rw [← Nat.sub_add_cancel (le_max_right m k), pow_add]
    exact Ideal.mul_mem_left _ _ hk

end CommSemiring

section QuotientProd

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The canonical ring isomorphism `((R × S) ⧸ I.prod J) ≃+* (R ⧸ I) × (S ⧸ J)` between the
quotient of a product ring by a product ideal and the product of the factor quotients. -/
@[expose]
def quotientProdEquiv (I : Ideal R) (J : Ideal S) :
    ((R × S) ⧸ I.prod J) ≃+* (R ⧸ I) × (S ⧸ J) where
  toFun := Ideal.Quotient.lift (I.prod J) ((Ideal.Quotient.mk I).prodMap (Ideal.Quotient.mk J))
    fun _ hx ↦ Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hx.1)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx.2)
  invFun p := Quotient.liftOn₂ p.1 p.2
    (fun r s ↦ Ideal.Quotient.mk (I.prod J) (r, s)) fun _ _ _ _ hr hs ↦
      Ideal.Quotient.eq.mpr ⟨(Submodule.quotientRel_def I).mp hr,
        (Submodule.quotientRel_def J).mp hs⟩
  left_inv x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨x, y⟩ ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  map_mul' := map_mul _
  map_add' := map_add _

/-- Action of `Ideal.quotientProdEquiv I J` on a quotient class modulo `I.prod J`. -/
@[simp, grind =]
theorem quotientProdEquiv_mk (I : Ideal R) (J : Ideal S) (x : R × S) :
    quotientProdEquiv I J (Ideal.Quotient.mk (I.prod J) x) =
      (Ideal.Quotient.mk I x.1, Ideal.Quotient.mk J x.2) :=
  rfl

/-- Action of `(Ideal.quotientProdEquiv I J).symm` on a pair of quotient classes. -/
@[simp, grind =]
theorem quotientProdEquiv_symm_mk (I : Ideal R) (J : Ideal S) (r : R) (s : S) :
    (quotientProdEquiv I J).symm (Ideal.Quotient.mk I r, Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk (I.prod J) (r, s) :=
  rfl

end QuotientProd

end Ideal

/-! ### Adic topologies on product rings -/

section AdicProd

variable {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]

/-- If the topology on `R` is `I`-adic and the topology on `S` is `J`-adic, then the product
topology on `R × S` is `(I.prod J)`-adic. -/
theorem IsAdic.prod {I : Ideal R} {J : Ideal S} (hI : IsAdic I) (hJ : IsAdic J) :
    IsAdic (I.prod J) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := hJ ▸ J.nonarchimedean.toIsTopologicalRing
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun W hW ↦ ?_⟩
  · rw [Ideal.prod_pow, Ideal.coe_prod]
    exact (hI.isOpen_pow n).prod (hJ.isOpen_pow n)
  · rw [nhds_prod_eq] at hW
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hW
    obtain ⟨m, -, hm⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨k, -, hk⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp hV
    refine ⟨max m k, ?_⟩
    rw [Ideal.prod_pow, Ideal.coe_prod]
    exact (Set.prod_mono
      (Set.Subset.trans (Ideal.pow_le_pow_right (le_max_left m k)) hm)
      (Set.Subset.trans (Ideal.pow_le_pow_right (le_max_right m k)) hk)).trans hUV

/-- The product topology on `R × S` is `(I.prod J)`-adic if and only if the topology on `R` is
`I`-adic and the topology on `S` is `J`-adic. -/
@[simp, grind =]
theorem isAdic_prod_iff {I : Ideal R} {J : Ideal S} :
    IsAdic (I.prod J) ↔ IsAdic I ∧ IsAdic J := by
  refine ⟨fun hIJ ↦ ⟨?_, ?_⟩, fun ⟨hI, hJ⟩ ↦ hI.prod hJ⟩
  · simpa only [Ideal.map_fst_prod] using
      hIJ.map_of_isOpenQuotientMap (RingHom.fst R S) isOpenQuotientMap_fst
  · simpa only [Ideal.map_snd_prod] using
      hIJ.map_of_isOpenQuotientMap (RingHom.snd R S) isOpenQuotientMap_snd

end AdicProd

/-- The `(I.prod J)`-adic topology on `R × S` coincides with the product of the `I`-adic topology
on `R` and the `J`-adic topology on `S`. -/
@[simp]
theorem Ideal.adicTopology_prod {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) :
    (I.prod J).adicTopology =
      @instTopologicalSpaceProd R S I.adicTopology J.adicTopology :=
  (@IsAdic.prod R S _ _ I.adicTopology J.adicTopology I J rfl rfl).symm

/-! ### Integral closedness of product subrings -/

namespace Subring

section ProdIntegrallyClosed

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem isIntegrallyClosedIn_of_prod_left {S : Subring A} {T : Subring B}
    [hST : IsIntegrallyClosedIn (S.prod T) (A × B)] :
    IsIntegrallyClosedIn S A := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun a ⟨p, hp, hroot⟩ ↦ ?_
  by_cases hdeg : p.natDegree = 0
  · have hone : (1 : A) = 0 := by
      simpa [Polynomial.eq_one_of_monic_natDegree_zero hp hdeg] using hroot
    have ha0 : a = 0 := by rw [← mul_one a, hone, mul_zero]
    exact ha0 ▸ S.zero_mem
  · let q : Polynomial (S.prod T) := Polynomial.X ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree,
        Polynomial.C (⟨((p.coeff i : A), (0 : B)), (p.coeff i).property, T.zero_mem⟩ : S.prod T) *
          Polynomial.X ^ i
    have hq_monic : q.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hmi
      · exact absurd hmi (ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) hm))
      · rw [mul_zero]
    have hq_eval : Polynomial.eval₂ (S.prod T).subtype (a, (0 : B)) q = 0 := by
      rw [← Polynomial.coe_eval₂RingHom]
      simp only [q, map_add, map_pow, map_sum, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      ext
      · simp only [Subring.coe_subtype, Prod.fst_add, Prod.pow_fst, Prod.fst_sum, Prod.fst_mul,
          Prod.fst_zero]
        have hp_sum := Polynomial.eval₂_eq_sum_range (p := p) (algebraMap S A) a
        rw [hroot, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, add_comm] at hp_sum
        exact hp_sum.symm
      · simp only [Subring.coe_subtype, Prod.snd_add, Prod.pow_snd, Prod.snd_sum, Prod.snd_mul,
          Prod.snd_zero, zero_pow hdeg, zero_mul, Finset.sum_const_zero, add_zero]
    have hmem : ((a, (0 : B)) : A × B) ∈ S.prod T :=
      Subring.isIntegrallyClosedIn_iff.mp hST ⟨q, hq_monic, hq_eval⟩
    exact (Subring.mem_prod.mp hmem).1

/-- If `S` is integrally closed in `A` and `T` is integrally closed in `B`, then the product
subring `S.prod T` is integrally closed in `A × B`. -/
instance isIntegrallyClosedIn_prod (S : Subring A) (T : Subring B)
    [IsIntegrallyClosedIn S A] [IsIntegrallyClosedIn T B] :
    IsIntegrallyClosedIn (S.prod T) (A × B) := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ Subring.mem_prod.mpr ?_
  have hx1 : x ∈ S.comap (RingHom.fst A B) :=
    Subring.isIntegrallyClosedIn_iff.mp inferInstance
      (hx.map_of_comp_eq (Subring.inclusion fun _ hy ↦ (Subring.mem_prod.mp hy).1)
        (RingHom.id (A × B)) rfl)
  have hx2 : x ∈ T.comap (RingHom.snd A B) :=
    Subring.isIntegrallyClosedIn_iff.mp inferInstance
      (hx.map_of_comp_eq (Subring.inclusion fun _ hy ↦ (Subring.mem_prod.mp hy).2)
        (RingHom.id (A × B)) rfl)
  exact ⟨hx1, hx2⟩

/-- A product subring `S.prod T` is integrally closed in `A × B` if and only if `S` is integrally
closed in `A` and `T` is integrally closed in `B`. -/
theorem isIntegrallyClosedIn_prod_iff {S : Subring A} {T : Subring B} :
    IsIntegrallyClosedIn (S.prod T) (A × B) ↔
      IsIntegrallyClosedIn S A ∧ IsIntegrallyClosedIn T B := by
  refine ⟨fun hST ↦ ⟨isIntegrallyClosedIn_of_prod_left (hST := hST), ?_⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  let σ : S.prod T ≃+* T.prod S :=
    { toFun := fun x ↦ ⟨(x.val.2, x.val.1), (Subring.mem_prod.mp x.property).2,
      (Subring.mem_prod.mp x.property).1⟩
      invFun := fun y ↦ ⟨(y.val.2, y.val.1), (Subring.mem_prod.mp y.property).2,
        (Subring.mem_prod.mp y.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hTS : IsIntegrallyClosedIn (T.prod S) (B × A) :=
    hST.of_ringEquiv σ RingEquiv.prodComm fun _ ↦ rfl
  exact isIntegrallyClosedIn_of_prod_left (hST := hTS)

end ProdIntegrallyClosed

end Subring

/-! ### Pairs of definition, Huber rings, Tate rings, adic morphisms, Huber pairs, and reductions -/

namespace TauCeti.Huber

/-! #### Product pairs of definition -/

namespace PairOfDefinition

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

/-- The product pair of definition `P.prod Q` on `A × B` attached to pairs of definition
`P = (A₀, I)` on `A` and `Q = (B₀, J)` on `B`, with ring of definition `A₀ × B₀` and ideal of
definition `(I × J).comap (Subring.prodEquiv A₀ B₀)`. -/
@[expose]
def prod (P : PairOfDefinition A) (Q : PairOfDefinition B) : PairOfDefinition (A × B) where
  ringOfDefinition := P.ringOfDefinition.prod Q.ringOfDefinition
  isOpen_ringOfDefinition := by
    rw [Subring.coe_prod]
    exact P.isOpen_ringOfDefinition.prod Q.isOpen_ringOfDefinition
  idealOfDefinition :=
    (P.idealOfDefinition.prod Q.idealOfDefinition).comap
      (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition)
  fg_idealOfDefinition := by
    rw [← Ideal.map_symm]
    exact (P.fg_idealOfDefinition.prod Q.fg_idealOfDefinition).map
      (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition).symm.toRingHom
  isAdic_idealOfDefinition := by
    have hind : IsInducing (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition) :=
      ((IsInducing.subtypeVal : IsInducing (Subtype.val : P.ringOfDefinition → A)).prodMap
        (IsInducing.subtypeVal : IsInducing (Subtype.val : Q.ringOfDefinition → B))).of_comp_iff.mp
        IsInducing.subtypeVal
    exact (P.isAdic_idealOfDefinition.prod Q.isAdic_idealOfDefinition).comap
      (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition) hind

/-- Unfolding equation for `TauCeti.Huber.PairOfDefinition.prod`. -/
theorem prod_def (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    P.prod Q =
      { ringOfDefinition := P.ringOfDefinition.prod Q.ringOfDefinition
        isOpen_ringOfDefinition := by
          rw [Subring.coe_prod]
          exact P.isOpen_ringOfDefinition.prod Q.isOpen_ringOfDefinition
        idealOfDefinition :=
          (P.idealOfDefinition.prod Q.idealOfDefinition).comap
            (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition)
        fg_idealOfDefinition := by
          rw [← Ideal.map_symm]
          exact (P.fg_idealOfDefinition.prod Q.fg_idealOfDefinition).map
            (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition).symm.toRingHom
        isAdic_idealOfDefinition := by
          have hind : IsInducing (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition) :=
            ((IsInducing.subtypeVal :
                IsInducing (Subtype.val : P.ringOfDefinition → A)).prodMap
              (IsInducing.subtypeVal :
                IsInducing (Subtype.val : Q.ringOfDefinition → B))).of_comp_iff.mp
              IsInducing.subtypeVal
          exact (P.isAdic_idealOfDefinition.prod Q.isAdic_idealOfDefinition).comap
            (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition) hind } :=
  rfl

/-- The ring of definition of `P.prod Q` is the product subring
`P.ringOfDefinition.prod Q.ringOfDefinition`. -/
@[simp, grind =]
theorem prod_ringOfDefinition (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    (P.prod Q).ringOfDefinition = P.ringOfDefinition.prod Q.ringOfDefinition :=
  rfl

/-- The ideal of definition of `P.prod Q` is the preimage of
`P.idealOfDefinition.prod Q.idealOfDefinition` along `Subring.prodEquiv`. -/
@[simp, grind =]
theorem prod_idealOfDefinition (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    (P.prod Q).idealOfDefinition =
      (P.idealOfDefinition.prod Q.idealOfDefinition).comap
        (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition :
          P.ringOfDefinition.prod Q.ringOfDefinition →+*
            P.ringOfDefinition × Q.ringOfDefinition) :=
  rfl

/-- The `n`-th basic open additive subgroup of `P.prod Q` in `A × B` is the product of the `n`-th
basic open additive subgroups of `P` and `Q`. -/
@[simp, grind =]
theorem prod_idealImage (P : PairOfDefinition A) (Q : PairOfDefinition B) (n : ℕ) :
    (P.prod Q).idealImage n = (P.idealImage n).prod (Q.idealImage n) := by
  let f : P.ringOfDefinition.prod Q.ringOfDefinition →+*
      P.ringOfDefinition × Q.ringOfDefinition :=
    Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition
  have hpow :
      ((P.idealOfDefinition.prod Q.idealOfDefinition).comap f) ^ n =
      ((P.idealOfDefinition ^ n).prod (Q.idealOfDefinition ^ n)).comap f := by
    rw [← Ideal.prod_pow, Ideal.comap_pow_of_ringEquiv]
  ext ⟨a, b⟩
  rw [mem_idealImage, AddSubgroup.mem_prod, mem_idealImage, mem_idealImage]
  change (∃ z ∈ ((P.idealOfDefinition.prod Q.idealOfDefinition).comap f) ^ n,
    (z : A × B) = (a, b)) ↔ _
  rw [hpow]
  constructor
  · rintro ⟨z, hz, hz_eq⟩
    rw [Ideal.mem_comap, Ideal.mem_prod] at hz
    have hfst : ((Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition z).1 : A) = a :=
      congrArg Prod.fst hz_eq
    have hsnd : ((Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition z).2 : B) = b :=
      congrArg Prod.snd hz_eq
    exact ⟨⟨_, hz.1, hfst⟩, ⟨_, hz.2, hsnd⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    refine ⟨(Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition).symm (x, y), ?_, rfl⟩
    rw [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply, Ideal.mem_prod]
    exact ⟨hx, hy⟩

/-- Underlying set equality for the `n`-th ideal image of `P.prod Q`. -/
theorem coe_prod_idealImage (P : PairOfDefinition A) (Q : PairOfDefinition B) (n : ℕ) :
    ((P.prod Q).idealImage n : Set (A × B)) =
      (P.idealImage n : Set A) ×ˢ (Q.idealImage n : Set B) := by
  rw [prod_idealImage, AddSubgroup.coe_prod]

/-- The extended ideal of definition of `P.prod Q` in `A × B` is the product of the extended ideals
of definition of `P` in `A` and `Q` in `B`. -/
@[simp, grind =]
theorem prod_extendedIdealOfDefinition (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    (P.prod Q).extendedIdealOfDefinition =
      P.extendedIdealOfDefinition.prod Q.extendedIdealOfDefinition := by
  let e := Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition
  let f : P.ringOfDefinition.prod Q.ringOfDefinition →+*
      P.ringOfDefinition × Q.ringOfDefinition := e
  have hf : Function.Surjective f := e.surjective
  have hsub : (P.ringOfDefinition.prod Q.ringOfDefinition).subtype =
      (P.ringOfDefinition.subtype.prodMap Q.ringOfDefinition.subtype).comp f := by
    ext x <;> rfl
  rw [extendedIdealOfDefinition_def]
  change Ideal.map (P.ringOfDefinition.prod Q.ringOfDefinition).subtype
      ((P.idealOfDefinition.prod Q.idealOfDefinition).comap f) =
    P.extendedIdealOfDefinition.prod Q.extendedIdealOfDefinition
  rw [hsub, ← Ideal.map_map, Ideal.map_comap_of_surjective f hf, Ideal.map_prodMap,
    ← extendedIdealOfDefinition_def, ← extendedIdealOfDefinition_def]

end PairOfDefinition

/-! #### Huber rings and Tate rings under direct products -/

section HuberTateProd

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- A product of Huber rings equipped with the product topology is a Huber ring. -/
instance IsHuberRing.instProd [IsHuberRing A] [IsHuberRing B] : IsHuberRing (A × B) :=
  ⟨IsHuberRing.nonempty_pairOfDefinition (A := A).elim fun P ↦
    IsHuberRing.nonempty_pairOfDefinition (A := B).elim fun Q ↦ ⟨P.prod Q⟩⟩

/-- A product ring `A × B` is a Huber ring if and only if both factors `A` and `B` are Huber
rings. -/
@[simp, grind =]
theorem isHuberRing_prod_iff : IsHuberRing (A × B) ↔ IsHuberRing A ∧ IsHuberRing B :=
  ⟨fun h ↦
    have := h
    ⟨IsHuberRing.of_isOpenQuotientMap (f := RingHom.fst A B) isOpenQuotientMap_fst,
      IsHuberRing.of_isOpenQuotientMap (f := RingHom.snd A B) isOpenQuotientMap_snd⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A product ring `A × B` is a Tate ring if and only if both factors `A` and `B` are Tate
rings. -/
@[simp, grind =]
theorem isTateRing_prod_iff : IsTateRing (A × B) ↔ IsTateRing A ∧ IsTateRing B := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨hA, hB⟩ := isHuberRing_prod_iff.mp h.toIsHuberRing
  exact ⟨IsTateRing.of_continuous (A := A × B) (B := A) (φ := RingHom.fst A B) continuous_fst,
    IsTateRing.of_continuous (A := A × B) (B := B) (φ := RingHom.snd A B) continuous_snd⟩

end HuberTateProd

/-! #### Adic homomorphisms into and between product Huber rings -/

section AdicHomProd

variable {A B C A₁ B₁ A₂ B₂ : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
  [CommRing A₁] [TopologicalSpace A₁] [IsTopologicalRing A₁]
  [CommRing B₁] [TopologicalSpace B₁] [IsTopologicalRing B₁]
  [CommRing A₂] [TopologicalSpace A₂] [IsTopologicalRing A₂]
  [CommRing B₂] [TopologicalSpace B₂] [IsTopologicalRing B₂]

/-- The first coordinate projection `A × B →+* A` from a product of Huber rings is adic. -/
instance IsAdicHom.fst [IsHuberRing A] [IsHuberRing B] : IsAdicHom (RingHom.fst A B) :=
  IsAdicHom.of_isOpenQuotientMap isOpenQuotientMap_fst

/-- The second coordinate projection `A × B →+* B` from a product of Huber rings is adic. -/
instance IsAdicHom.snd [IsHuberRing A] [IsHuberRing B] : IsAdicHom (RingHom.snd A B) :=
  IsAdicHom.of_isOpenQuotientMap isOpenQuotientMap_snd

/-- The paired ring homomorphism `f.prod g : C →+* A × B` of two adic homomorphisms is adic. -/
theorem IsAdicHom.prod {f : C →+* A} {g : C →+* B} (hf : IsAdicHom f) (hg : IsAdicHom g) :
    IsAdicHom (f.prod g) := by
  obtain ⟨P, QA, -, -⟩ := hf.exists_pairOfDefinition
  obtain ⟨-, QB, -, -⟩ := hg.exists_pairOfDefinition
  have : IsHuberRing C := ⟨⟨P⟩⟩
  have : IsHuberRing A := ⟨⟨QA⟩⟩
  have : IsHuberRing B := ⟨⟨QB⟩⟩
  refine IsAdicHom.of_continuous_isOpen_map (hf.continuous.prodMk hg.continuous) fun I hI ↦ ?_
  rw [Ideal.map_ringHomProd, Ideal.coe_prod]
  exact (hf.isOpen_map hI).prod (hg.isOpen_map hI)

/-- A paired ring homomorphism `f.prod g : C →+* A × B` is adic if and only if both `f` and `g`
are adic. -/
@[simp, grind =]
theorem isAdicHom_prod_iff {f : C →+* A} {g : C →+* B} :
    IsAdicHom (f.prod g) ↔ IsAdicHom f ∧ IsAdicHom g := by
  refine ⟨fun hfg ↦ ?_, fun ⟨hf, hg⟩ ↦ hf.prod hg⟩
  obtain ⟨-, QAB, -, -⟩ := hfg.exists_pairOfDefinition
  have hAB : IsHuberRing (A × B) := ⟨⟨QAB⟩⟩
  obtain ⟨hA, hB⟩ := isHuberRing_prod_iff.mp hAB
  exact ⟨RingHom.fst_comp_prod f g ▸ (IsAdicHom.fst (A := A) (B := B)).comp hfg,
    RingHom.snd_comp_prod f g ▸ (IsAdicHom.snd (A := A) (B := B)).comp hfg⟩

/-- The product ring homomorphism `f.prodMap g : A₁ × B₁ →+* A₂ × B₂` of two adic homomorphisms is
adic. -/
theorem IsAdicHom.prodMap {f : A₁ →+* A₂} {g : B₁ →+* B₂} (hf : IsAdicHom f) (hg : IsAdicHom g) :
    IsAdicHom (f.prodMap g) := by
  obtain ⟨PA₁, -, -, -⟩ := hf.exists_pairOfDefinition
  obtain ⟨PB₁, -, -, -⟩ := hg.exists_pairOfDefinition
  have : IsHuberRing A₁ := ⟨⟨PA₁⟩⟩
  have : IsHuberRing B₁ := ⟨⟨PB₁⟩⟩
  rw [RingHom.prodMap_def]
  exact (hf.comp IsAdicHom.fst).prod (hg.comp IsAdicHom.snd)

/-- A product ring homomorphism `f.prodMap g : A₁ × B₁ →+* A₂ × B₂` is adic if and only if both
`f` and `g` are adic. -/
@[simp, grind =]
theorem isAdicHom_prodMap_iff {f : A₁ →+* A₂} {g : B₁ →+* B₂} :
    IsAdicHom (f.prodMap g) ↔ IsAdicHom f ∧ IsAdicHom g := by
  refine ⟨fun hfg ↦ ?_, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩
  obtain ⟨PAB₁, QAB₂, -, -⟩ := hfg.exists_pairOfDefinition
  obtain ⟨hA₁, hB₁⟩ := isHuberRing_prod_iff.mp ⟨⟨PAB₁⟩⟩
  obtain ⟨hA₂, hB₂⟩ := isHuberRing_prod_iff.mp ⟨⟨QAB₂⟩⟩
  have hf_cont : Continuous f := by
    have hcomp : (f : A₁ → A₂) = fun a ↦ (f.prodMap g (a, 0)).1 := funext fun _ ↦ rfl
    rw [hcomp]
    exact continuous_fst.comp (hfg.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cont : Continuous g := by
    have hcomp : (g : B₁ → B₂) = fun b ↦ (f.prodMap g (0, b)).2 := funext fun _ ↦ rfl
    rw [hcomp]
    exact continuous_snd.comp (hfg.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨IsAdicHom.of_continuous_isOpen_map hf_cont fun I₁ hI₁ ↦ ?_,
    IsAdicHom.of_continuous_isOpen_map hg_cont fun J₁ hJ₁ ↦ ?_⟩
  · have hopen : IsOpen (((I₁.prod (⊤ : Ideal B₁)).map (f.prodMap g) : Ideal (A₂ × B₂)) :
        Set (A₂ × B₂)) := by
      refine hfg.isOpen_map ?_
      rw [Ideal.coe_prod, Submodule.top_coe]
      exact hI₁.prod isOpen_univ
    have himg := isOpenMap_fst _ hopen
    rwa [← RingHom.coe_fst, ← Ideal.map_eq_image_of_surjective (RingHom.fst A₂ B₂)
      Prod.fst_surjective, Ideal.map_prodMap, Ideal.map_fst_prod] at himg
  · have hopen : IsOpen ((((⊤ : Ideal A₁).prod J₁).map (f.prodMap g) : Ideal (A₂ × B₂)) :
        Set (A₂ × B₂)) := by
      refine hfg.isOpen_map ?_
      rw [Ideal.coe_prod, Submodule.top_coe]
      exact isOpen_univ.prod hJ₁
    have himg := isOpenMap_snd _ hopen
    rwa [← RingHom.coe_snd, ← Ideal.map_eq_image_of_surjective (RingHom.snd A₂ B₂)
      Prod.snd_surjective, Ideal.map_prodMap, Ideal.map_snd_prod] at himg

end AdicHomProd

/-! #### Rings of integral elements and categorical products of Huber pairs -/

section IntegralElementsProd

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B]

/-- The product `Aplus.prod Bplus` of rings of integral elements of `A` and `B` is a ring of
integral elements of `A × B`. -/
theorem IsRingOfIntegralElements.prod {Aplus : Subring A} {Bplus : Subring B}
    (hA : IsRingOfIntegralElements Aplus) (hB : IsRingOfIntegralElements Bplus) :
    IsRingOfIntegralElements (Aplus.prod Bplus) where
  isOpen := by
    rw [Subring.coe_prod]
    exact hA.isOpen.prod hB.isOpen
  isIntegrallyClosedIn :=
    have := hA.isIntegrallyClosedIn
    have := hB.isIntegrallyClosedIn
    inferInstance
  le_powerBoundedSubring := by
    rw [powerBoundedSubring_prod]
    exact Subring.prod_mono hA.le_powerBoundedSubring hB.le_powerBoundedSubring

/-- A product subring `Aplus.prod Bplus` is a ring of integral elements of `A × B` if and only if
`Aplus` is a ring of integral elements of `A` and `Bplus` is a ring of integral elements of `B`. -/
@[simp, grind =]
theorem isRingOfIntegralElements_prod_iff {Aplus : Subring A} {Bplus : Subring B} :
    IsRingOfIntegralElements (Aplus.prod Bplus) ↔
      IsRingOfIntegralElements Aplus ∧ IsRingOfIntegralElements Bplus := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ hA.prod hB⟩
  obtain ⟨hIC_A, hIC_B⟩ := Subring.isIntegrallyClosedIn_prod_iff.mp h.isIntegrallyClosedIn
  have hopen_A : IsOpen (Aplus : Set A) := by
    have hpre : (Aplus : Set A) = (fun a : A ↦ (a, (0 : B))) ⁻¹' (Aplus.prod Bplus : Set (A × B)) :=
      Set.ext fun a ↦ ⟨fun ha ↦ Subring.mem_prod.mpr ⟨ha, Bplus.zero_mem⟩,
        fun hab ↦ (Subring.mem_prod.mp hab).1⟩
    rw [hpre]
    exact h.isOpen.preimage (continuous_id.prodMk continuous_const)
  have hopen_B : IsOpen (Bplus : Set B) := by
    have hpre : (Bplus : Set B) = (fun b : B ↦ ((0 : A), b)) ⁻¹' (Aplus.prod Bplus : Set (A × B)) :=
      Set.ext fun b ↦ ⟨fun hb ↦ Subring.mem_prod.mpr ⟨Aplus.zero_mem, hb⟩,
        fun hab ↦ (Subring.mem_prod.mp hab).2⟩
    rw [hpre]
    exact h.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hpb := h.le_powerBoundedSubring
  rw [powerBoundedSubring_prod] at hpb
  refine ⟨⟨hopen_A, hIC_A, fun a ha ↦ ?_⟩, ⟨hopen_B, hIC_B, fun b hb ↦ ?_⟩⟩
  · have hab : ((a, (0 : B)) : A × B) ∈ Aplus.prod Bplus :=
      Subring.mem_prod.mpr ⟨ha, Bplus.zero_mem⟩
    exact (Subring.mem_prod.mp (hpb hab)).1
  · have hab : (((0 : A), b) : A × B) ∈ Aplus.prod Bplus :=
      Subring.mem_prod.mpr ⟨Aplus.zero_mem, hb⟩
    exact (Subring.mem_prod.mp (hpb hab)).2

end IntegralElementsProd

namespace Pair

variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]

/-- The binary product `(A × B, A⁺ × B⁺)` of two Huber pairs `(A, A⁺)` and `(B, B⁺)`. -/
@[expose]
def prod (S : Pair A) (T : Pair B) : Pair (A × B) where
  plus := S.plus.prod T.plus
  isRingOfIntegralElements := S.isRingOfIntegralElements.prod T.isRingOfIntegralElements

/-- Unfolding equation for `TauCeti.Huber.Pair.prod`. -/
theorem prod_def (S : Pair A) (T : Pair B) :
    S.prod T =
      { plus := S.plus.prod T.plus
        isRingOfIntegralElements := S.isRingOfIntegralElements.prod T.isRingOfIntegralElements } :=
  rfl

/-- The ring of integral elements of `S.prod T` is `S.plus.prod T.plus`. -/
@[simp, grind =]
theorem prod_plus (S : Pair A) (T : Pair B) :
    (S.prod T).plus = S.plus.prod T.plus :=
  rfl

/-- The product of the power-bounded Huber pairs `(A, A°)` and `(B, B°)` is the power-bounded Huber
pair `(A × B, (A × B)°)`. -/
@[simp, grind =]
theorem powerBounded_prod :
    (powerBounded A).prod (powerBounded B) = powerBounded (A × B) := by
  ext x
  simp [Subring.mem_prod]

/-- First coordinate projection `(A × B, A⁺ × B⁺) → (A, A⁺)` of Huber pairs. -/
@[expose]
def Hom.fst (S : Pair A) (T : Pair B) : Hom (S.prod T) S where
  toRingHom := RingHom.fst A B
  continuous_toRingHom := continuous_fst
  map_mem_plus _ hx := (Subring.mem_prod.mp hx).1

/-- Second coordinate projection `(A × B, A⁺ × B⁺) → (B, B⁺)` of Huber pairs. -/
@[expose]
def Hom.snd (S : Pair A) (T : Pair B) : Hom (S.prod T) T where
  toRingHom := RingHom.snd A B
  continuous_toRingHom := continuous_snd
  map_mem_plus _ hx := (Subring.mem_prod.mp hx).2

/-- The underlying ring homomorphism of `Hom.fst S T` is `RingHom.fst A B`. -/
@[simp, grind =]
theorem Hom.toRingHom_fst (S : Pair A) (T : Pair B) :
    (Hom.fst S T).toRingHom = RingHom.fst A B :=
  rfl

/-- The underlying ring homomorphism of `Hom.snd S T` is `RingHom.snd A B`. -/
@[simp, grind =]
theorem Hom.toRingHom_snd (S : Pair A) (T : Pair B) :
    (Hom.snd S T).toRingHom = RingHom.snd A B :=
  rfl

/-- Universal pairing `(C, C⁺) → (A × B, A⁺ × B⁺)` of two Huber pair morphisms. -/
@[expose]
def Hom.prod {U : Pair C} {S : Pair A} {T : Pair B} (f : Hom U S) (g : Hom U T) :
    Hom U (S.prod T) where
  toRingHom := f.toRingHom.prod g.toRingHom
  continuous_toRingHom := f.continuous_toRingHom.prodMk g.continuous_toRingHom
  map_mem_plus c hc := Subring.mem_prod.mpr ⟨f.map_mem_plus c hc, g.map_mem_plus c hc⟩

/-- Unfolding equation for `TauCeti.Huber.Pair.Hom.prod`. -/
theorem Hom.prod_def {U : Pair C} {S : Pair A} {T : Pair B} (f : Hom U S) (g : Hom U T) :
    f.prod g =
      { toRingHom := f.toRingHom.prod g.toRingHom
        continuous_toRingHom := f.continuous_toRingHom.prodMk g.continuous_toRingHom
        map_mem_plus := fun c hc ↦
          Subring.mem_prod.mpr ⟨f.map_mem_plus c hc, g.map_mem_plus c hc⟩ } :=
  rfl

/-- The underlying ring homomorphism of `f.prod g` is `f.toRingHom.prod g.toRingHom`. -/
@[simp, grind =]
theorem Hom.toRingHom_prod {U : Pair C} {S : Pair A} {T : Pair B} (f : Hom U S) (g : Hom U T) :
    (f.prod g).toRingHom = f.toRingHom.prod g.toRingHom :=
  rfl

/-- Composing `Hom.fst S T` with `f.prod g` recovers `f`. -/
@[simp, grind =]
theorem Hom.fst_comp_prod {U : Pair C} {S : Pair A} {T : Pair B} (f : Hom U S) (g : Hom U T) :
    (Hom.fst S T).comp (f.prod g) = f := by
  ext c
  simp

/-- Composing `Hom.snd S T` with `f.prod g` recovers `g`. -/
@[simp, grind =]
theorem Hom.snd_comp_prod {U : Pair C} {S : Pair A} {T : Pair B} (f : Hom U S) (g : Hom U T) :
    (Hom.snd S T).comp (f.prod g) = g := by
  ext c
  simp

/-- Pairing the first and second projections of a Huber pair morphism `h : Hom U (S.prod T)`
recovers `h`. -/
@[simp, grind =]
theorem Hom.prod_eta {U : Pair C} {S : Pair A} {T : Pair B} (h : Hom U (S.prod T)) :
    ((Hom.fst S T).comp h).prod ((Hom.snd S T).comp h) = h := by
  ext c <;> simp

/-- Pairing `Hom.fst S T` and `Hom.snd S T` yields the identity morphism on `S.prod T`. -/
@[simp, grind =]
theorem Hom.prod_fst_snd (S : Pair A) (T : Pair B) :
    (Hom.fst S T).prod (Hom.snd S T) = Hom.id (S.prod T) := by
  ext x <;> simp

/-- Uniqueness half of the categorical product universal property for Huber pairs: a morphism into
`S.prod T` is uniquely determined by its composites with `Hom.fst S T` and `Hom.snd S T`. -/
theorem Hom.prod_unique {U : Pair C} {S : Pair A} {T : Pair B} {f : Hom U S} {g : Hom U T}
    {h : Hom U (S.prod T)} (hf : (Hom.fst S T).comp h = f) (hg : (Hom.snd S T).comp h = g) :
    h = f.prod g := by
  rw [← hf, ← hg, Hom.prod_eta]

/-- Universal mapping equivalence exhibiting `S.prod T` with projections `Hom.fst S T` and
`Hom.snd S T` as the categorical product in Huber pairs:
`Hom U (S.prod T) ≃ Hom U S × Hom U T`. -/
@[expose]
def Hom.prodEquiv (U : Pair C) (S : Pair A) (T : Pair B) :
    Hom U (S.prod T) ≃ Hom U S × Hom U T where
  toFun h := ((Hom.fst S T).comp h, (Hom.snd S T).comp h)
  invFun fg := fg.1.prod fg.2
  left_inv := Hom.prod_eta
  right_inv fg := Prod.ext (Hom.fst_comp_prod fg.1 fg.2) (Hom.snd_comp_prod fg.1 fg.2)

/-- Forward evaluation of `Hom.prodEquiv U S T` sends `h` to its two coordinate composites. -/
@[simp, grind =]
theorem Hom.prodEquiv_apply (U : Pair C) (S : Pair A) (T : Pair B) (h : Hom U (S.prod T)) :
    Hom.prodEquiv U S T h = ((Hom.fst S T).comp h, (Hom.snd S T).comp h) :=
  rfl

/-- Inverse evaluation of `Hom.prodEquiv U S T` pairs two factor morphisms via `Hom.prod`. -/
@[simp, grind =]
theorem Hom.prodEquiv_symm_apply (U : Pair C) (S : Pair A) (T : Pair B)
    (fg : Hom U S × Hom U T) :
    (Hom.prodEquiv U S T).symm fg = fg.1.prod fg.2 :=
  rfl

end Pair

/-! #### Canonical reduction of a product -/

section CanonicalReductionProd

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
  [ContinuousMul A] [CommRing B] [TopologicalSpace B] [NonarchimedeanAddGroup B] [ContinuousMul B]

/-- Under `powerBoundedSubringProdEquiv A B : (A × B)° ≃+* A° × B°`, the ideal `(A × B)°°` of
topologically nilpotent elements maps onto the product ideal `A°° × B°°`. -/
@[simp, grind =]
theorem map_powerBoundedSubringProdEquiv_topologicallyNilpotentIdeal :
    (topologicallyNilpotentIdeal (A × B)).map
        (powerBoundedSubringProdEquiv A B :
          powerBoundedSubring (A × B) →+* powerBoundedSubring A × powerBoundedSubring B) =
      (topologicallyNilpotentIdeal A).prod (topologicallyNilpotentIdeal B) := by
  ext y
  have hsurj : Function.Surjective
      (powerBoundedSubringProdEquiv A B :
        powerBoundedSubring (A × B) →+* powerBoundedSubring A × powerBoundedSubring B) :=
    (powerBoundedSubringProdEquiv A B).surjective
  rw [Ideal.mem_map_iff_of_surjective _ hsurj, Ideal.mem_prod, mem_topologicallyNilpotentIdeal,
    mem_topologicallyNilpotentIdeal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_topologicallyNilpotentIdeal, Prod.isTopologicallyNilpotent_iff] at hx
    rwa [RingHom.coe_coe, coe_powerBoundedSubringProdEquiv_fst,
      coe_powerBoundedSubringProdEquiv_snd]
  · intro hy
    refine ⟨(powerBoundedSubringProdEquiv A B).symm y, ?_,
      (powerBoundedSubringProdEquiv A B).apply_symm_apply y⟩
    rwa [mem_topologicallyNilpotentIdeal, coe_powerBoundedSubringProdEquiv_symm,
      Prod.isTopologicallyNilpotent_iff]

variable (A B) in
/-- Canonical ring isomorphism between the canonical reduction `(A × B)° / (A × B)°°` of a product
of nonarchimedean commutative rings with continuous multiplication and the product
`(A° / A°°) × (B° / B°°)` of their canonical reductions. -/
@[expose]
def canonicalReductionProdEquiv :
    CanonicalReduction (A × B) ≃+* CanonicalReduction A × CanonicalReduction B :=
  (Ideal.quotientEquiv (topologicallyNilpotentIdeal (A × B))
      ((topologicallyNilpotentIdeal A).prod (topologicallyNilpotentIdeal B))
      (powerBoundedSubringProdEquiv A B)
      map_powerBoundedSubringProdEquiv_topologicallyNilpotentIdeal.symm).trans
    (Ideal.quotientProdEquiv (topologicallyNilpotentIdeal A) (topologicallyNilpotentIdeal B))

/-- Unfolding equation for `TauCeti.Huber.canonicalReductionProdEquiv`. -/
theorem canonicalReductionProdEquiv_def :
    canonicalReductionProdEquiv A B =
      (Ideal.quotientEquiv (topologicallyNilpotentIdeal (A × B))
          ((topologicallyNilpotentIdeal A).prod (topologicallyNilpotentIdeal B))
          (powerBoundedSubringProdEquiv A B)
          map_powerBoundedSubringProdEquiv_topologicallyNilpotentIdeal.symm).trans
        (Ideal.quotientProdEquiv (topologicallyNilpotentIdeal A) (topologicallyNilpotentIdeal B)) :=
  rfl

/-- Action of `canonicalReductionProdEquiv A B` on a residue class modulo `(A × B)°°`. -/
@[simp, grind =]
theorem canonicalReductionProdEquiv_mk (x : powerBoundedSubring (A × B)) :
    canonicalReductionProdEquiv A B
        (Ideal.Quotient.mk (topologicallyNilpotentIdeal (A × B)) x) =
      (Ideal.Quotient.mk (topologicallyNilpotentIdeal A) (powerBoundedSubringProdEquiv A B x).1,
        Ideal.Quotient.mk (topologicallyNilpotentIdeal B) (powerBoundedSubringProdEquiv A B x).2) :=
  rfl

/-- Action of `(canonicalReductionProdEquiv A B).symm` on a pair of residue classes modulo `A°°`
and `B°°`. -/
@[simp, grind =]
theorem canonicalReductionProdEquiv_symm_mk (a : powerBoundedSubring A)
    (b : powerBoundedSubring B) :
    (canonicalReductionProdEquiv A B).symm
        (Ideal.Quotient.mk (topologicallyNilpotentIdeal A) a,
          Ideal.Quotient.mk (topologicallyNilpotentIdeal B) b) =
      Ideal.Quotient.mk (topologicallyNilpotentIdeal (A × B))
        ((powerBoundedSubringProdEquiv A B).symm (a, b)) := by
  apply (canonicalReductionProdEquiv A B).injective
  rw [RingEquiv.apply_symm_apply, canonicalReductionProdEquiv_mk, RingEquiv.apply_symm_apply]

end CanonicalReductionProd

/-! #### Nontrivial `p`-adic product witnesses separating Huber and Tate rings -/

section PadicWitnesses

/-- For any primes `p` and `q`, the product `ℤ_[p] × ℤ_[q]` of `p`-adic and `q`-adic integer rings
is a Huber ring that is not a Tate ring. -/
theorem not_isTateRing_padicInt_prod_padicInt {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    ¬ IsTateRing (ℤ_[p] × ℤ_[q]) := by
  rw [isTateRing_prod_iff]
  exact fun h ↦ PadicInt.not_isTateRing h.1

/-- For any primes `p` and `q`, the mixed product `ℚ_[p] × ℤ_[q]` of a Tate `p`-adic field and a
non-Tate `q`-adic integer ring is a Huber ring that is not a Tate ring, demonstrating that one Tate
factor does not suffice for `IsTateRing (A × B)`. -/
theorem not_isTateRing_padic_prod_padicInt {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    ¬ IsTateRing (ℚ_[p] × ℤ_[q]) := by
  rw [isTateRing_prod_iff]
  exact fun h ↦ PadicInt.not_isTateRing h.2

/-- Concrete nontrivial product Huber ring witness `ℤ_[2] × ℤ_[3]` that is Huber yet not Tate. -/
theorem isHuberRing_padicInt_two_prod_three :
    Nontrivial (ℤ_[2] × ℤ_[3]) ∧ IsHuberRing (ℤ_[2] × ℤ_[3]) ∧ ¬ IsTateRing (ℤ_[2] × ℤ_[3]) :=
  ⟨inferInstance, inferInstance, not_isTateRing_padicInt_prod_padicInt⟩

/-- Concrete nontrivial mixed product witness `ℚ_[2] × ℤ_[3]` whose first factor `ℚ_[2]` is Tate
while `ℚ_[2] × ℤ_[3]` is Huber yet not Tate, with adic coordinate projections. -/
theorem isHuberRing_padic_two_prod_padicInt_three :
    Nontrivial ℚ_[2] ∧ Nontrivial ℤ_[3] ∧ IsTateRing ℚ_[2] ∧ IsHuberRing (ℚ_[2] × ℤ_[3]) ∧
      ¬ IsTateRing (ℚ_[2] × ℤ_[3]) ∧ IsAdicHom (RingHom.fst ℚ_[2] ℤ_[3]) ∧
      IsAdicHom (RingHom.snd ℚ_[2] ℤ_[3]) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    not_isTateRing_padic_prod_padicInt, inferInstance, inferInstance⟩

/-- Concrete nontrivial product Tate ring witness `ℚ_[2] × ℚ_[3]` with distinct residue
characteristics `2` and `3`. -/
theorem isTateRing_padic_two_prod_three :
    Nontrivial (ℚ_[2] × ℚ_[3]) ∧ IsTateRing (ℚ_[2] × ℚ_[3]) :=
  ⟨inferInstance, inferInstance⟩

end PadicWitnesses

end TauCeti.Huber
