module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Augmentation Ideal, Quotient Algebra, and Ideal Lattice of Trivial Square-Zero Extensions

For a commutative semiring (or ring) `R` and a symmetric `R`-bimodule `M`, the trivial square-zero
extension `TrivSqZeroExt R M` carries the augmentation homomorphism
`TrivSqZeroExt.fstHom R R M : TrivSqZeroExt R M →ₐ[R] R` whose kernel is the square-zero ideal
`TrivSqZeroExt.kerIdeal R M`. This module develops the membership, nilpotency, and degeneracy API
of `kerIdeal R M`, pullback invariance of `kerIdeal` along `TrivSqZeroExt.map`, the `R`-linear
identification `kerIdeal R M ≃ₗ[R] M`, the canonical quotient `R`-algebra and ring isomorphisms
`(TrivSqZeroExt R M ⧸ kerIdeal R M) ≃ₐ[R] R`, split ideals of the form `J ⊕ N`, the order
isomorphisms identifying ideals below `kerIdeal R M` with `R`-submodules of `M` and ideals above
`kerIdeal R M` with ideals of `R`, and a concrete principal ideal of `TrivSqZeroExt ℤ ℤ` that is
incomparable with `kerIdeal ℤ ℤ` and does not split as `J ⊕ N`.

## Main definitions

- `PaperLib.TrivSqZeroExt.kerIdealLinearEquiv`: canonical `R`-linear isomorphism
  `kerIdeal R M ≃ₗ[R] M`.
- `PaperLib.TrivSqZeroExt.quotientKerIdealAlgEquiv`,
  `PaperLib.TrivSqZeroExt.quotientKerIdealRingEquiv`: canonical quotient `R`-algebra and ring
  isomorphisms `(TrivSqZeroExt R M ⧸ kerIdeal R M) ≃ₐ[R] R` and
  `(TrivSqZeroExt R M ⧸ kerIdeal R M) ≃+* R`.
- `PaperLib.TrivSqZeroExt.prodIdeal`, `PaperLib.TrivSqZeroExt.submoduleOrderIsoIdealLEKerIdeal`,
  `PaperLib.TrivSqZeroExt.idealOrderIsoIdealGEKerIdeal`: split ideals `J ⊕ N` satisfying
  `J • M ≤ N` and the order isomorphisms `Submodule R M ≃o Set.Iic (kerIdeal R M)` and
  `Ideal R ≃o Set.Ici (kerIdeal R M)`.
- `PaperLib.TrivSqZeroExt.intNonSplitGen`, `PaperLib.TrivSqZeroExt.intNonSplitIdeal`: explicit
  principal ideal `Ideal.span {inl 2 + inr 1}` in `TrivSqZeroExt ℤ ℤ`.

## Main results

- `PaperLib.TrivSqZeroExt.kerIdeal_def`, `PaperLib.TrivSqZeroExt.mem_kerIdeal_iff`,
  `PaperLib.TrivSqZeroExt.inr_mem_kerIdeal`, `PaperLib.TrivSqZeroExt.inl_mem_kerIdeal_iff`:
  definitional characterization and coordinate membership API for `TrivSqZeroExt.kerIdeal`.
- `PaperLib.TrivSqZeroExt.kerIdeal_mul_kerIdeal`, `PaperLib.TrivSqZeroExt.kerIdeal_pow_eq_bot`,
  `PaperLib.TrivSqZeroExt.isNilpotent_kerIdeal`, `PaperLib.TrivSqZeroExt.kerIdeal_eq_bot_iff`,
  `PaperLib.TrivSqZeroExt.kerIdeal_ne_bot_iff`, `PaperLib.TrivSqZeroExt.kerIdeal_eq_top_iff`:
  square-zero vanishing, higher-power vanishing, nilpotency, and triviality/degeneracy criteria
  for `kerIdeal R M`.
- `PaperLib.TrivSqZeroExt.comap_map_kerIdeal`: pullback invariance of the augmentation ideal
  along `TrivSqZeroExt.map`.
- `PaperLib.TrivSqZeroExt.not_intNonSplitIdeal_le_kerIdeal`,
  `PaperLib.TrivSqZeroExt.not_kerIdeal_le_intNonSplitIdeal`,
  `PaperLib.TrivSqZeroExt.not_exists_prodIdeal_eq_intNonSplitIdeal`: witness of a non-split ideal
  outside `Set.Iic (kerIdeal ℤ ℤ) ∪ Set.Ici (kerIdeal ℤ ℤ)`.

## References

- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
- D. D. Anderson and M. Winders, *Idealization of a Module*, J. Commut. Algebra **1** (2009),
  no. 1, 3–56, doi:10.1216/jca-2009-1-1-3.
- N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
* C. Bakkari, S. Kabbaj, N. Mahdou, *Trivial extensions defined by Prufer conditions*,
  arXiv:0808.0275 (2008) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section AugmentationIdeal

variable {R M : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

variable (R M) in
/-- `TrivSqZeroExt.kerIdeal R M` is the ring-homomorphism kernel of the augmentation projection
`TrivSqZeroExt.fstHom R R M`. -/
theorem kerIdeal_def : kerIdeal R M = RingHom.ker (fstHom R R M : TrivSqZeroExt R M →+* R) :=
  rfl

/-- An element `x : TrivSqZeroExt R M` belongs to `TrivSqZeroExt.kerIdeal R M` if and only if its
first coordinate `x.fst` vanishes. -/
@[simp, grind =]
theorem mem_kerIdeal_iff {x : TrivSqZeroExt R M} : x ∈ kerIdeal R M ↔ x.fst = 0 :=
  Iff.rfl

/-- Every module element `inr m` lies in the augmentation ideal `TrivSqZeroExt.kerIdeal R M`. -/
@[grind ←]
theorem inr_mem_kerIdeal (m : M) : inr m ∈ kerIdeal R M := by
  simp

/-- A scalar element `inl r` lies in `TrivSqZeroExt.kerIdeal R M` if and only if `r = 0`. -/
@[grind =]
theorem inl_mem_kerIdeal_iff {r : R} : (inl r : TrivSqZeroExt R M) ∈ kerIdeal R M ↔ r = 0 := by
  simp

variable (R M) in
/-- The product of the augmentation ideal `TrivSqZeroExt.kerIdeal R M` with itself is the zero
ideal. -/
theorem kerIdeal_mul_kerIdeal : kerIdeal R M * kerIdeal R M = ⊥ := by
  simpa only [sq] using kerIdeal_sq R M

variable (R M) in
/-- Every power `(kerIdeal R M) ^ n` of exponent `n ≥ 2` vanishes. -/
theorem kerIdeal_pow_eq_bot {n : ℕ} (hn : 2 ≤ n) : kerIdeal R M ^ n = ⊥ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, kerIdeal_sq, Ideal.bot_mul]

variable (R M) in
/-- The augmentation ideal `TrivSqZeroExt.kerIdeal R M` is nilpotent (of nilpotency index at most
`2`). -/
theorem isNilpotent_kerIdeal : IsNilpotent (kerIdeal R M) :=
  ⟨2, kerIdeal_sq R M⟩

/-- The augmentation ideal `TrivSqZeroExt.kerIdeal R M` is the bottom ideal if and only if `M` is
a subsingleton. -/
@[simp, grind =]
theorem kerIdeal_eq_bot_iff : kerIdeal R M = ⊥ ↔ Subsingleton M := by
  rw [eq_bot_iff]
  constructor
  · intro h
    refine subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ ?_
    have hm : (inr m : TrivSqZeroExt R M) = 0 := Ideal.mem_bot.mp (h (inr_mem_kerIdeal m))
    exact inr_injective (hm.trans (inr_zero R).symm)
  · intro h x hx
    rw [(mem_kerIdeal_iff_inr R M x).mp hx, @Subsingleton.elim M h x.snd 0, inr_zero]
    exact Submodule.zero_mem ⊥

/-- The augmentation ideal `TrivSqZeroExt.kerIdeal R M` is nonzero if and only if `M` is
nontrivial. -/
theorem kerIdeal_ne_bot_iff : kerIdeal R M ≠ ⊥ ↔ Nontrivial M := by
  rw [ne_eq, kerIdeal_eq_bot_iff, not_subsingleton_iff_nontrivial]

/-- The augmentation ideal `TrivSqZeroExt.kerIdeal R M` is the unit ideal if and only if the base
semiring `R` is a subsingleton. -/
@[simp, grind =]
theorem kerIdeal_eq_top_iff : kerIdeal R M = ⊤ ↔ Subsingleton R := by
  rw [Ideal.eq_top_iff_one, mem_kerIdeal_iff, fst_one, eq_comm, subsingleton_iff_zero_eq_one]

end AugmentationIdeal

section Functoriality

variable {R M N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommMonoid N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]

/-- Pulling back the augmentation ideal `TrivSqZeroExt.kerIdeal R N` along `TrivSqZeroExt.map f`
for any `R`-linear map `f : M →ₗ[R] N` recovers `TrivSqZeroExt.kerIdeal R M`. -/
theorem comap_map_kerIdeal (f : M →ₗ[R] N) :
    (kerIdeal R N).comap (map f).toRingHom = kerIdeal R M := by
  ext x
  simp

end Functoriality

section KernelModuleEquiv

variable {R M : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

variable (R M) in
/-- The canonical `R`-linear equivalence `kerIdeal R M ≃ₗ[R] M` between the augmentation ideal of
`TrivSqZeroExt R M` and the module summand `M`, given by `snd` and `inr`. -/
@[expose] def kerIdealLinearEquiv : kerIdeal R M ≃ₗ[R] M where
  toFun x := x.val.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨inr m, inr_mem_kerIdeal m⟩
  left_inv x := Subtype.ext ((mem_kerIdeal_iff_inr R M x.val).mp x.property).symm
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.kerIdealLinearEquiv`. -/
theorem kerIdealLinearEquiv_def :
    kerIdealLinearEquiv R M =
      { toFun := fun x ↦ x.val.snd
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun m ↦ ⟨inr m, inr_mem_kerIdeal m⟩
        left_inv := fun x ↦ Subtype.ext ((mem_kerIdeal_iff_inr R M x.val).mp x.property).symm
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Applying `PaperLib.TrivSqZeroExt.kerIdealLinearEquiv R M` to `x : kerIdeal R M` extracts
`x.1.snd`. -/
@[simp, grind =]
theorem kerIdealLinearEquiv_apply (x : kerIdeal R M) :
    kerIdealLinearEquiv R M x = x.val.snd :=
  rfl

/-- The inverse of `PaperLib.TrivSqZeroExt.kerIdealLinearEquiv R M` maps `m : M` to
`⟨inr m, _⟩`. -/
@[simp, grind =]
theorem kerIdealLinearEquiv_symm_apply (m : M) :
    (kerIdealLinearEquiv R M).symm m = ⟨inr m, inr_mem_kerIdeal m⟩ :=
  rfl

end KernelModuleEquiv

section QuotientEquiv

variable {R M : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

variable (R M) in
/-- The canonical `R`-algebra isomorphism `(TrivSqZeroExt R M ⧸ kerIdeal R M) ≃ₐ[R] R` induced by
the augmentation projection `TrivSqZeroExt.fstHom R R M` and its right inverse `TrivSqZeroExt.inl`.
-/
@[expose] noncomputable def quotientKerIdealAlgEquiv :
    (TrivSqZeroExt R M ⧸ kerIdeal R M) ≃ₐ[R] R :=
  Ideal.quotientKerAlgEquivOfRightInverse (f := fstHom R R M) (g := inl) (fun r ↦ fst_inl M r)

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.quotientKerIdealAlgEquiv` via
`Ideal.quotientKerAlgEquivOfRightInverse`. -/
theorem quotientKerIdealAlgEquiv_def :
    quotientKerIdealAlgEquiv R M =
      Ideal.quotientKerAlgEquivOfRightInverse (f := fstHom R R M) (g := inl)
        (fun r ↦ fst_inl M r) :=
  rfl

/-- `PaperLib.TrivSqZeroExt.quotientKerIdealAlgEquiv R M` sends the residue class of `x` to
`x.fst`. -/
@[simp, grind =]
theorem quotientKerIdealAlgEquiv_mk (x : TrivSqZeroExt R M) :
    quotientKerIdealAlgEquiv R M (Ideal.Quotient.mk (kerIdeal R M) x) = x.fst :=
  rfl

/-- The inverse of `PaperLib.TrivSqZeroExt.quotientKerIdealAlgEquiv R M` sends `r : R` to the
residue class of `inl r`. -/
@[simp, grind =]
theorem quotientKerIdealAlgEquiv_symm_apply (r : R) :
    (quotientKerIdealAlgEquiv R M).symm r = Ideal.Quotient.mk (kerIdeal R M) (inl r) :=
  rfl

variable (R M) in
/-- The canonical ring isomorphism `(TrivSqZeroExt R M ⧸ kerIdeal R M) ≃+* R` underlying
`PaperLib.TrivSqZeroExt.quotientKerIdealAlgEquiv`. -/
@[expose] noncomputable def quotientKerIdealRingEquiv :
    (TrivSqZeroExt R M ⧸ kerIdeal R M) ≃+* R :=
  (quotientKerIdealAlgEquiv R M).toRingEquiv

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.quotientKerIdealRingEquiv` as the `RingEquiv`
underlying `PaperLib.TrivSqZeroExt.quotientKerIdealAlgEquiv`. -/
theorem quotientKerIdealRingEquiv_def :
    quotientKerIdealRingEquiv R M = (quotientKerIdealAlgEquiv R M).toRingEquiv :=
  rfl

/-- `PaperLib.TrivSqZeroExt.quotientKerIdealRingEquiv R M` sends the residue class of `x` to
`x.fst`. -/
@[simp, grind =]
theorem quotientKerIdealRingEquiv_mk (x : TrivSqZeroExt R M) :
    quotientKerIdealRingEquiv R M (Ideal.Quotient.mk (kerIdeal R M) x) = x.fst :=
  rfl

/-- The inverse of `PaperLib.TrivSqZeroExt.quotientKerIdealRingEquiv R M` sends `r : R` to the
residue class of `inl r`. -/
@[simp, grind =]
theorem quotientKerIdealRingEquiv_symm_apply (r : R) :
    (quotientKerIdealRingEquiv R M).symm r = Ideal.Quotient.mk (kerIdeal R M) (inl r) :=
  rfl

end QuotientEquiv

section SplitIdealAndLowerLattice

variable {R M : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

/-- Given an ideal `J` of `R` and an `R`-submodule `N` of `M` satisfying `∀ r ∈ J, ∀ m : M,
r • m ∈ N` (i.e. `J • ⊤ ≤ N`), `PaperLib.TrivSqZeroExt.prodIdeal J N hJN` is the split ideal
`J ⊕ N` of `TrivSqZeroExt R M` consisting of pairs `(r, m)` with `r ∈ J` and `m ∈ N`. -/
@[expose] def prodIdeal (J : Ideal R) (N : Submodule R M) (hJN : ∀ r ∈ J, ∀ m : M, r • m ∈ N) :
    Ideal (TrivSqZeroExt R M) where
  carrier := {x | x.fst ∈ J ∧ x.snd ∈ N}
  zero_mem' := ⟨J.zero_mem, N.zero_mem⟩
  add_mem' ha hb := ⟨J.add_mem ha.1 hb.1, N.add_mem ha.2 hb.2⟩
  smul_mem' c x hx := by
    refine ⟨J.mul_mem_left c.fst hx.1, ?_⟩
    change c.fst • x.snd + MulOpposite.op x.fst • c.snd ∈ N
    rw [op_smul_eq_smul]
    exact N.add_mem (N.smul_mem c.fst hx.2) (hJN x.fst hx.1 c.snd)

/-- Carrier characterization of `PaperLib.TrivSqZeroExt.prodIdeal`. -/
theorem prodIdeal_def (J : Ideal R) (N : Submodule R M) (hJN : ∀ r ∈ J, ∀ m : M, r • m ∈ N) :
    (prodIdeal J N hJN : Set (TrivSqZeroExt R M)) = {x | x.fst ∈ J ∧ x.snd ∈ N} :=
  rfl

/-- An element `x : TrivSqZeroExt R M` belongs to `PaperLib.TrivSqZeroExt.prodIdeal J N hJN` if
and only if `x.fst ∈ J` and `x.snd ∈ N`. -/
@[simp, grind =]
theorem mem_prodIdeal_iff {J : Ideal R} {N : Submodule R M}
    {hJN : ∀ r ∈ J, ∀ m : M, r • m ∈ N} {x : TrivSqZeroExt R M} :
    x ∈ prodIdeal J N hJN ↔ x.fst ∈ J ∧ x.snd ∈ N :=
  Iff.rfl

/-- `inl r` belongs to `PaperLib.TrivSqZeroExt.prodIdeal J N hJN` if and only if `r ∈ J`. -/
@[grind =]
theorem inl_mem_prodIdeal_iff {J : Ideal R} {N : Submodule R M}
    {hJN : ∀ r ∈ J, ∀ m : M, r • m ∈ N} {r : R} :
    inl r ∈ prodIdeal J N hJN ↔ r ∈ J := by
  simp [N.zero_mem]

/-- `inr m` belongs to `PaperLib.TrivSqZeroExt.prodIdeal J N hJN` if and only if `m ∈ N`. -/
@[grind =]
theorem inr_mem_prodIdeal_iff {J : Ideal R} {N : Submodule R M}
    {hJN : ∀ r ∈ J, ∀ m : M, r • m ∈ N} {m : M} :
    inr m ∈ prodIdeal J N hJN ↔ m ∈ N := by
  simp [J.zero_mem]

variable (R M) in
/-- The split ideal `⊥ ⊕ ⊤` equals the augmentation ideal `TrivSqZeroExt.kerIdeal R M`. -/
@[simp]
theorem prodIdeal_bot_top_eq_kerIdeal :
    prodIdeal (⊥ : Ideal R) (⊤ : Submodule R M) (fun _ _ _ ↦ Submodule.mem_top) =
      kerIdeal R M := by
  ext x
  simp

variable (R M) in
/-- The split ideal `⊤ ⊕ ⊤` is the top ideal of `TrivSqZeroExt R M`. -/
@[simp]
theorem prodIdeal_top_top :
    prodIdeal (⊤ : Ideal R) (⊤ : Submodule R M) (fun _ _ _ ↦ Submodule.mem_top) = ⊤ := by
  ext x
  simp

variable (R M) in
/-- The order isomorphism `Submodule R M ≃o Set.Iic (kerIdeal R M)` between `R`-submodules of `M`
and ideals of `TrivSqZeroExt R M` contained in the augmentation ideal `kerIdeal R M`, sending
`N ≤ M` to `⊥ ⊕ N` and `I ≤ kerIdeal R M` to `inr⁻¹(I)`. -/
@[expose] def submoduleOrderIsoIdealLEKerIdeal : Submodule R M ≃o Set.Iic (kerIdeal R M) where
  toFun N :=
    ⟨prodIdeal ⊥ N (fun r hr m ↦ by rw [Ideal.mem_bot.mp hr, zero_smul]; exact N.zero_mem),
      fun _ hx ↦ mem_kerIdeal_iff.mpr (Ideal.mem_bot.mp hx.1)⟩
  invFun I := (I.val.restrictScalars R).comap (inrHom R M)
  left_inv N := by
    ext m
    simp
  right_inv I := by
    ext x
    simp only [mem_prodIdeal_iff, Ideal.mem_bot, Submodule.mem_comap,
      Submodule.restrictScalars_mem, inrHom_apply]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hx : x = inr x.snd := (mem_kerIdeal_iff_inr R M x).mp (mem_kerIdeal_iff.mpr hx1)
      exact hx ▸ hx2
    · intro hx
      have hker : x ∈ kerIdeal R M := I.property hx
      refine ⟨mem_kerIdeal_iff.mp hker, ?_⟩
      have hxeq : x = inr x.snd := (mem_kerIdeal_iff_inr R M x).mp hker
      exact hxeq ▸ hx
  map_rel_iff' {N₁ N₂} := by
    constructor
    · intro h m hm
      have hm' :
          inr m ∈
            prodIdeal ⊥ N₁
              (fun r hr m ↦ by rw [Ideal.mem_bot.mp hr, zero_smul]; exact N₁.zero_mem) := by
        simpa using hm
      simpa using h hm'
    · rintro h x ⟨hx1, hx2⟩
      exact ⟨hx1, h hx2⟩

/-- Definitional unfolding of the underlying ideal of
`PaperLib.TrivSqZeroExt.submoduleOrderIsoIdealLEKerIdeal`. -/
theorem submoduleOrderIsoIdealLEKerIdeal_def (N : Submodule R M) :
    (submoduleOrderIsoIdealLEKerIdeal R M N : Ideal (TrivSqZeroExt R M)) =
      prodIdeal ⊥ N
        (fun r hr m ↦ by rw [Ideal.mem_bot.mp hr, zero_smul]; exact N.zero_mem) :=
  rfl

/-- An element `x : TrivSqZeroExt R M` lies in the ideal attached to `N : Submodule R M` via
`submoduleOrderIsoIdealLEKerIdeal` if and only if `x.fst = 0` and `x.snd ∈ N`. -/
@[simp, grind =]
theorem mem_submoduleOrderIsoIdealLEKerIdeal_iff {N : Submodule R M} {x : TrivSqZeroExt R M} :
    x ∈ (submoduleOrderIsoIdealLEKerIdeal R M N : Ideal (TrivSqZeroExt R M)) ↔
      x.fst = 0 ∧ x.snd ∈ N := by
  simp [submoduleOrderIsoIdealLEKerIdeal_def]

/-- An element `m : M` lies in `(submoduleOrderIsoIdealLEKerIdeal R M).symm I` if and only if
`inr m ∈ I`. -/
@[simp, grind =]
theorem mem_submoduleOrderIsoIdealLEKerIdeal_symm_iff
    {I : Set.Iic (kerIdeal R M)} {m : M} :
    m ∈ (submoduleOrderIsoIdealLEKerIdeal R M).symm I ↔ inr m ∈ (I : Ideal (TrivSqZeroExt R M)) :=
  Iff.rfl

end SplitIdealAndLowerLattice

section UpperIdealLattice

variable {R M : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

variable (R M) in
/-- The order isomorphism `Ideal R ≃o Set.Ici (kerIdeal R M)` between ideals of `R` and ideals of
`TrivSqZeroExt R M` containing the augmentation ideal `kerIdeal R M`, sending `J ≤ R` to the
preimage `fst⁻¹(J) = J ⊕ M` and `I ≥ kerIdeal R M` to `inl⁻¹(I)`. -/
@[expose] def idealOrderIsoIdealGEKerIdeal : Ideal R ≃o Set.Ici (kerIdeal R M) where
  toFun J := ⟨J.comap (fstHom R R M).toRingHom, Ideal.comap_mono bot_le⟩
  invFun I := I.val.comap (inlHom R M)
  left_inv J := by
    ext r
    simp
  right_inv I := by
    ext x
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply,
      inlHom_apply]
    constructor
    · intro hx
      rw [← inl_fst_add_inr_snd_eq x]
      exact I.val.add_mem hx (I.property (inr_mem_kerIdeal x.snd))
    · intro hx
      have hsub : inl x.fst = x - inr x.snd := eq_sub_of_add_eq (inl_fst_add_inr_snd_eq x)
      rw [hsub]
      exact I.val.sub_mem hx (I.property (inr_mem_kerIdeal x.snd))
  map_rel_iff' {J₁ J₂} := by
    constructor
    · intro h r hr
      have hr' : (inl r : TrivSqZeroExt R M) ∈ J₁.comap (fstHom R R M).toRingHom := by
        simpa using hr
      simpa using h hr'
    · exact fun h ↦ Ideal.comap_mono h

/-- Definitional unfolding of the underlying ideal of
`PaperLib.TrivSqZeroExt.idealOrderIsoIdealGEKerIdeal`. -/
theorem idealOrderIsoIdealGEKerIdeal_def (J : Ideal R) :
    (idealOrderIsoIdealGEKerIdeal R M J : Ideal (TrivSqZeroExt R M)) =
      J.comap (fstHom R R M).toRingHom :=
  rfl

/-- An element `x : TrivSqZeroExt R M` lies in the ideal attached to `J : Ideal R` via
`idealOrderIsoIdealGEKerIdeal` if and only if `x.fst ∈ J`. -/
@[simp, grind =]
theorem mem_idealOrderIsoIdealGEKerIdeal_iff {J : Ideal R} {x : TrivSqZeroExt R M} :
    x ∈ (idealOrderIsoIdealGEKerIdeal R M J : Ideal (TrivSqZeroExt R M)) ↔ x.fst ∈ J :=
  Iff.rfl

/-- An element `r : R` lies in `(idealOrderIsoIdealGEKerIdeal R M).symm I` if and only if
`inl r ∈ I`. -/
@[simp, grind =]
theorem mem_idealOrderIsoIdealGEKerIdeal_symm_iff
    {I : Set.Ici (kerIdeal R M)} {r : R} :
    r ∈ (idealOrderIsoIdealGEKerIdeal R M).symm I ↔ inl r ∈ (I : Ideal (TrivSqZeroExt R M)) :=
  Iff.rfl

end UpperIdealLattice

section NonSplitWitness

/-- The element `2 + ε = inl 2 + inr 1` in `TrivSqZeroExt ℤ ℤ`, generating a non-split principal
ideal incomparable with `kerIdeal ℤ ℤ`. -/
@[expose] def intNonSplitGen : TrivSqZeroExt ℤ ℤ :=
  inl 2 + inr 1

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.intNonSplitGen`. -/
theorem intNonSplitGen_def : intNonSplitGen = inl 2 + inr 1 :=
  rfl

/-- The scalar coordinate of `PaperLib.TrivSqZeroExt.intNonSplitGen` is `2`. -/
@[simp, grind =]
theorem fst_intNonSplitGen : intNonSplitGen.fst = 2 := by
  simp [intNonSplitGen]

/-- The module coordinate of `PaperLib.TrivSqZeroExt.intNonSplitGen` is `1`. -/
@[simp, grind =]
theorem snd_intNonSplitGen : intNonSplitGen.snd = 1 := by
  simp [intNonSplitGen]

/-- The principal ideal generated by `inl 2 + inr 1` in `TrivSqZeroExt ℤ ℤ`, which neither lies
below `kerIdeal ℤ ℤ`, nor contains `kerIdeal ℤ ℤ`, nor splits as `prodIdeal J N hJN`. -/
@[expose] def intNonSplitIdeal : Ideal (TrivSqZeroExt ℤ ℤ) :=
  Ideal.span {intNonSplitGen}

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.intNonSplitIdeal`. -/
theorem intNonSplitIdeal_def : intNonSplitIdeal = Ideal.span {intNonSplitGen} :=
  rfl

/-- The generator `PaperLib.TrivSqZeroExt.intNonSplitGen` belongs to
`PaperLib.TrivSqZeroExt.intNonSplitIdeal`. -/
theorem intNonSplitGen_mem_intNonSplitIdeal : intNonSplitGen ∈ intNonSplitIdeal :=
  Ideal.subset_span rfl

/-- The scalar component `inl 2` does not belong to `PaperLib.TrivSqZeroExt.intNonSplitIdeal`. -/
theorem inl_two_notMem_intNonSplitIdeal :
    (inl 2 : TrivSqZeroExt ℤ ℤ) ∉ intNonSplitIdeal := by
  intro h
  rw [intNonSplitIdeal, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h1 : (2 : ℤ) = 2 * c.fst := by
    simpa [intNonSplitGen] using congrArg fst hc
  have h2 : (0 : ℤ) = 2 * c.snd + c.fst := by
    simpa [intNonSplitGen] using congrArg snd hc
  omega

/-- The square-zero generator `inr 1` does not belong to
`PaperLib.TrivSqZeroExt.intNonSplitIdeal`. -/
theorem inr_one_notMem_intNonSplitIdeal :
    (inr 1 : TrivSqZeroExt ℤ ℤ) ∉ intNonSplitIdeal := by
  intro h
  have hsub : (inl 2 : TrivSqZeroExt ℤ ℤ) = intNonSplitGen - inr 1 :=
    eq_sub_of_add_eq rfl
  apply inl_two_notMem_intNonSplitIdeal
  rw [hsub]
  exact intNonSplitIdeal.sub_mem intNonSplitGen_mem_intNonSplitIdeal h

/-- `PaperLib.TrivSqZeroExt.intNonSplitIdeal` is not contained in `kerIdeal ℤ ℤ`. -/
theorem not_intNonSplitIdeal_le_kerIdeal :
    ¬ intNonSplitIdeal ≤ kerIdeal ℤ ℤ := by
  intro h
  have hmem := h intNonSplitGen_mem_intNonSplitIdeal
  rw [mem_kerIdeal_iff, fst_intNonSplitGen] at hmem
  omega

/-- `kerIdeal ℤ ℤ` is not contained in `PaperLib.TrivSqZeroExt.intNonSplitIdeal`. -/
theorem not_kerIdeal_le_intNonSplitIdeal :
    ¬ kerIdeal ℤ ℤ ≤ intNonSplitIdeal := by
  intro h
  exact inr_one_notMem_intNonSplitIdeal (h (inr_mem_kerIdeal 1))

/-- `PaperLib.TrivSqZeroExt.intNonSplitIdeal` cannot be written as
`PaperLib.TrivSqZeroExt.prodIdeal J N hJN` for any ideal `J` of `ℤ` and `ℤ`-submodule `N` of `ℤ`.
-/
theorem not_exists_prodIdeal_eq_intNonSplitIdeal :
    ¬ ∃ (J : Ideal ℤ) (N : Submodule ℤ ℤ) (hJN : ∀ r ∈ J, ∀ m : ℤ, r • m ∈ N),
      prodIdeal J N hJN = intNonSplitIdeal := by
  rintro ⟨J, N, hJN, hEq⟩
  have hgen : intNonSplitGen ∈ prodIdeal J N hJN := hEq ▸ intNonSplitGen_mem_intNonSplitIdeal
  rw [mem_prodIdeal_iff, fst_intNonSplitGen, snd_intNonSplitGen] at hgen
  have hinl : (inl 2 : TrivSqZeroExt ℤ ℤ) ∈ prodIdeal J N hJN := by
    rw [inl_mem_prodIdeal_iff]
    exact hgen.1
  exact inl_two_notMem_intNonSplitIdeal (hEq ▸ hinl)

end NonSplitWitness

end TrivSqZeroExt

end PaperLib
