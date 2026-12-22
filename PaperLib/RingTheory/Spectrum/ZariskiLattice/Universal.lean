module

public import PaperLib.Order.Lattice.LatticeSheaf
public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Basic
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Joyal Supports, Universal Property, and Functoriality of the Zariski Lattice

This module defines Joyal supports `Ring.IsJoyalSupport` / `Ring.JoyalSupport` (aliased as
`RingTheory.ZariskiSupport`) over commutative semirings, establishes Joyal's universal property
for `RingTheory.ZariskiLattice R`, proves that `RingTheory.ZariskiLattice.basicOpenSet R` is an
`Order.IsLatticeBasis`, and defines semiring-homomorphism functoriality.

## Main declarations

- `Ring.IsJoyalSupport`, `Ring.JoyalSupport`, `RingTheory.ZariskiSupport`: support maps
  $d \colon R \to L$ from a commutative semiring into a bounded distributive lattice satisfying
  $d(1) = \top$, $d(0) = \bot$, $d(ab) = d(a) \sqcap d(b)$, and $d(a + b) \le d(a) \sqcup d(b)$,
  together with radical-span bounds and homomorphic pre- and post-composition.
- `RingTheory.ZariskiLattice.basicOpenSupport`: the universal support
  $D \colon R \to \mathcal{L}_R$.
- `RingTheory.ZariskiLattice.lift`, `RingTheory.ZariskiLattice.lift_unique`,
  `RingTheory.ZariskiLattice.universalEquiv`: the unique bounded lattice homomorphism
  $\mathcal{L}_R \to L$ extending any support $d \colon R \to L$ and the resulting equivalence
  `BoundedLatticeHom (ZariskiLattice R) L ≃ ZariskiSupport R L`.
- `RingTheory.ZariskiLattice.id_eq_lift_basicOpen`,
  `RingTheory.ZariskiLattice.exists_fin_sup_basicOpen`,
  `RingTheory.ZariskiLattice.instIsLatticeBasisBasicOpenSet`: uniqueness applied to the identity
  morphism, finite-join generation, and the `Order.IsLatticeBasis` instance for basic opens.
- `RingTheory.ZariskiLattice.mapHom`: functoriality sending a semiring homomorphism `R →+* S` to
  a `BoundedLatticeHom (ZariskiLattice R) (ZariskiLattice S)`.
-/

public section

universe u v w

namespace Ring

section IsJoyalSupportSemiring

variable {R : Type u} [CommSemiring R] {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- A *Joyal support* `d : R → L` into a bounded distributive lattice sends `1 ↦ ⊤`, `0 ↦ ⊥`,
turns products into binary meets, and satisfies `d (f + g) ≤ d f ⊔ d g`. -/
def IsJoyalSupport (d : R → L) : Prop :=
  (d 1 = ⊤ ∧ d 0 = ⊥) ∧ (∀ f g : R, d (f * g) = d f ⊓ d g) ∧
    (∀ f g : R, d (f + g) ≤ d f ⊔ d g)

theorem isJoyalSupport_iff {d : R → L} :
    IsJoyalSupport d ↔ (d 1 = ⊤ ∧ d 0 = ⊥) ∧ (∀ f g : R, d (f * g) = d f ⊓ d g) ∧
      (∀ f g : R, d (f + g) ≤ d f ⊔ d g) := Iff.rfl

namespace IsJoyalSupport

theorem map_one {d : R → L} (hd : IsJoyalSupport d) : d 1 = ⊤ := hd.1.1

theorem map_zero {d : R → L} (hd : IsJoyalSupport d) : d 0 = ⊥ := hd.1.2

theorem map_mul {d : R → L} (hd : IsJoyalSupport d) (f g : R) : d (f * g) = d f ⊓ d g :=
  hd.2.1 f g

theorem map_add_le {d : R → L} (hd : IsJoyalSupport d) (f g : R) : d (f + g) ≤ d f ⊔ d g :=
  hd.2.2 f g

theorem map_mul_left_le {d : R → L} (hd : IsJoyalSupport d) (r f : R) : d (r * f) ≤ d f :=
  (hd.map_mul r f).trans_le inf_le_right

theorem map_mul_right_le {d : R → L} (hd : IsJoyalSupport d) (f r : R) : d (f * r) ≤ d f :=
  (hd.map_mul f r).trans_le inf_le_left

/-- Every unit of `R` has top Joyal support. -/
theorem eq_top_of_isUnit {d : R → L} (hd : IsJoyalSupport d) {u : R} (hu : IsUnit u) :
    d u = ⊤ := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact eq_top_iff.mpr <| hd.map_one.symm.trans_le <| hv ▸ hd.map_mul_right_le u v

/-- Positive powers preserve Joyal supports: `d (f ^ (n + 1)) = d f`. -/
theorem map_pow_succ {d : R → L} (hd : IsJoyalSupport d) (f : R) (n : ℕ) :
    d (f ^ (n + 1)) = d f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hd.map_mul, ih, inf_idem]

/-- Any upper bound on the Joyal supports of `s` bounds `d` on `Ideal.span s`. -/
theorem le_of_mem_span {d : R → L} (hd : IsJoyalSupport d) {s : Set R} {b : L}
    (hs : ∀ x ∈ s, d x ≤ b) {a : R} (ha : a ∈ Ideal.span s) : d a ≤ b := by
  refine Submodule.span_induction hs (by simp [hd.map_zero]) ?_ ?_ ha
  · intro x y _ _ hx hy; exact (hd.map_add_le x y).trans (sup_le hx hy)
  · intro r x _ hx; exact (hd.map_mul_left_le r x).trans hx

/-- Any upper bound on the Joyal supports of `s` bounds `d` on `(Ideal.span s).radical`. -/
theorem le_of_mem_radical_span {d : R → L} (hd : IsJoyalSupport d) {s : Set R} {b : L}
    (hs : ∀ x ∈ s, d x ≤ b) {a : R} (ha : a ∈ (Ideal.span s).radical) : d a ≤ b := by
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ha
  rw [← hd.map_pow_succ a k, pow_succ]
  exact hd.le_of_mem_span hs ((Ideal.span s).mul_mem_right a hk)

/-- If `a ∈ Ideal.span (g '' s)`, then `d a ≤ s.sup (d ∘ g)`. -/
theorem le_finset_sup_of_mem_span {d : R → L} (hd : IsJoyalSupport d) {ι : Type*} (s : Finset ι)
    (g : ι → R) {a : R} (ha : a ∈ Ideal.span (g '' (s : Set ι))) :
    d a ≤ s.sup (fun i ↦ d (g i)) :=
  hd.le_of_mem_span
    (by rintro _ ⟨i, hi, rfl⟩; exact Finset.le_sup (f := fun j ↦ d (g j)) hi) ha

/-- If `a ∈ (Ideal.span (g '' s)).radical`, then `d a ≤ s.sup (d ∘ g)`. -/
theorem le_finset_sup_of_mem_radical_span {d : R → L} (hd : IsJoyalSupport d) {ι : Type*}
    (s : Finset ι) (g : ι → R) {a : R} (ha : a ∈ (Ideal.span (g '' (s : Set ι))).radical) :
    d a ≤ s.sup (fun i ↦ d (g i)) :=
  hd.le_of_mem_radical_span
    (by rintro _ ⟨i, hi, rfl⟩; exact Finset.le_sup (f := fun j ↦ d (g j)) hi) ha

/-- List-fold domination on the radical of the ideal spanned by the entries of a list. -/
theorem le_foldr_of_mem_radical_span {d : R → L} (hd : IsJoyalSupport d) (l : List R) {a : R}
    (ha : a ∈ (Ideal.span {x : R | x ∈ l}).radical) :
    d a ≤ l.foldr (fun x acc ↦ d x ⊔ acc) ⊥ := by
  have hmem : ∀ m : List R, ∀ x ∈ m, d x ≤ m.foldr (fun y acc ↦ d y ⊔ acc) ⊥ := fun m ↦ by
    induction m with
    | nil => intro _ hx; cases hx
    | cons y tl ih =>
      intro x hx; rcases List.mem_cons.mp hx with rfl | htl
      · exact le_sup_left
      · exact (ih x htl).trans le_sup_right
  exact hd.le_of_mem_radical_span (hmem l) ha

/-- Precomposing a Joyal support with a semiring homomorphism yields a Joyal support. -/
theorem comp_ringHom {S : Type w} [CommSemiring S] {d : R → L} (hd : IsJoyalSupport d)
    (φ : S →+* R) : IsJoyalSupport (d ∘ φ) :=
  ⟨⟨by simp [hd.map_one], by simp [hd.map_zero]⟩, fun _ _ ↦ by simp [hd.map_mul],
    fun f g ↦ by simpa using hd.map_add_le (φ f) (φ g)⟩

/-- Postcomposing a Joyal support with a bounded lattice homomorphism yields a Joyal support. -/
theorem comp_boundedLatticeHom {M : Type w} [DistribLattice M] [BoundedOrder M] {d : R → L}
    (hd : IsJoyalSupport d) (ψ : BoundedLatticeHom L M) : IsJoyalSupport (ψ ∘ d) :=
  ⟨⟨by simp [hd.map_one], by simp [hd.map_zero]⟩, fun _ _ ↦ by simp [hd.map_mul, map_inf],
    fun f g ↦ (OrderHomClass.mono ψ (hd.map_add_le f g)).trans_eq (map_sup ψ _ _)⟩

end IsJoyalSupport

end IsJoyalSupportSemiring

/-- Over a commutative ring, Joyal supports are invariant under negation. -/
theorem IsJoyalSupport.map_neg {R : Type u} [CommRing R] {L : Type v} [DistribLattice L]
    [BoundedOrder L] {d : R → L} (hd : IsJoyalSupport d) (f : R) : d (-f) = d f := by
  rw [neg_eq_neg_one_mul, hd.map_mul, hd.eq_top_of_isUnit isUnit_neg_one, top_inf_eq]

/-- Bundled Joyal support from `R` to a bounded distributive lattice `L`. -/
@[ext]
structure JoyalSupport (R : Type u) (L : Type v) [CommSemiring R] [DistribLattice L]
    [BoundedOrder L] where
  /-- Underlying function of a Joyal support. -/
  toFun : R → L
  /-- A Joyal support sends `1` to `⊤`. -/
  map_one' : toFun 1 = ⊤
  /-- A Joyal support sends `0` to `⊥`. -/
  map_zero' : toFun 0 = ⊥
  /-- A Joyal support turns multiplication into binary meets. -/
  map_mul' : ∀ f g : R, toFun (f * g) = toFun f ⊓ toFun g
  /-- A Joyal support satisfies join subadditivity `d (f + g) ≤ d f ⊔ d g`. -/
  map_add_le' : ∀ f g : R, toFun (f + g) ≤ toFun f ⊔ toFun g

namespace JoyalSupport

section Semiring

variable {R : Type u} [CommSemiring R] {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- Function coercion for bundled Joyal supports. -/
instance instFunLike : FunLike (JoyalSupport R L) R L where
  coe := toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr

@[simp] theorem toFun_eq_coe (d : JoyalSupport R L) : d.toFun = d := rfl

@[simp, grind =] theorem mk_apply (f : R → L) (h1 : f 1 = ⊤) (h0 : f 0 = ⊥)
    (hm : ∀ a b, f (a * b) = f a ⊓ f b) (ha : ∀ a b, f (a + b) ≤ f a ⊔ f b) (r : R) :
    (mk f h1 h0 hm ha) r = f r := rfl

/-- Every bundled `JoyalSupport` satisfies `IsJoyalSupport`. -/
theorem isJoyalSupport (d : JoyalSupport R L) : IsJoyalSupport d :=
  ⟨⟨d.map_one', d.map_zero'⟩, d.map_mul', d.map_add_le'⟩

/-- Bundle a map satisfying `IsJoyalSupport` into a `JoyalSupport`. -/
@[expose] def ofIsJoyalSupport (d : R → L) (hd : IsJoyalSupport d) : JoyalSupport R L :=
  ⟨d, hd.map_one, hd.map_zero, hd.map_mul, hd.map_add_le⟩

@[simp, grind =] theorem ofIsJoyalSupport_apply (d : R → L) (hd : IsJoyalSupport d) (r : R) :
    ofIsJoyalSupport d hd r = d r := rfl

@[simp, grind =] theorem map_one (d : JoyalSupport R L) : d 1 = ⊤ := d.map_one'

@[simp, grind =] theorem map_zero (d : JoyalSupport R L) : d 0 = ⊥ := d.map_zero'

@[simp, grind =] theorem map_mul (d : JoyalSupport R L) (f g : R) : d (f * g) = d f ⊓ d g :=
  d.map_mul' f g

theorem map_add_le (d : JoyalSupport R L) (f g : R) : d (f + g) ≤ d f ⊔ d g := d.map_add_le' f g

/-- Precompose a bundled Joyal support with a semiring homomorphism. -/
@[expose] def compRingHom {S : Type w} [CommSemiring S] (d : JoyalSupport R L) (φ : S →+* R) :
    JoyalSupport S L :=
  ofIsJoyalSupport (d ∘ φ) (d.isJoyalSupport.comp_ringHom φ)

@[simp, grind =] theorem compRingHom_apply {S : Type w} [CommSemiring S] (d : JoyalSupport R L)
    (φ : S →+* R) (s : S) : d.compRingHom φ s = d (φ s) := rfl

/-- Postcompose a bundled Joyal support with a bounded lattice homomorphism. -/
@[expose] def compBoundedLatticeHom {M : Type w} [DistribLattice M] [BoundedOrder M]
    (ψ : BoundedLatticeHom L M) (d : JoyalSupport R L) : JoyalSupport R M :=
  ofIsJoyalSupport (ψ ∘ d) (d.isJoyalSupport.comp_boundedLatticeHom ψ)

@[simp, grind =] theorem compBoundedLatticeHom_apply {M : Type w} [DistribLattice M]
    [BoundedOrder M] (ψ : BoundedLatticeHom L M) (d : JoyalSupport R L) (r : R) :
    d.compBoundedLatticeHom ψ r = ψ (d r) := rfl

end Semiring

@[simp, grind =] theorem map_neg {R : Type u} [CommRing R] {L : Type v} [DistribLattice L]
    [BoundedOrder L] (d : JoyalSupport R L) (f : R) : d (-f) = d f :=
  d.isJoyalSupport.map_neg f

end JoyalSupport

end Ring

namespace RingTheory

/-- A support map from a commutative semiring `R` to a bounded distributive lattice `L`, sending
`1` to `⊤`, `0` to `⊥`, products to meets, and sums below joins. -/
abbrev ZariskiSupport (R : Type u) (L : Type v)
    [CommSemiring R] [DistribLattice L] [BoundedOrder L] : Type (max u v) :=
  Ring.JoyalSupport R L

namespace ZariskiSupport

section Basic

variable {R : Type u} {L : Type v} [CommSemiring R] [DistribLattice L] [BoundedOrder L]

/-- `FunLike` coercion for `ZariskiSupport R L`. -/
@[expose, instance_reducible]
def instFunLikeZariskiSupport : FunLike (ZariskiSupport R L) R L :=
  Ring.JoyalSupport.instFunLike

lemma instFunLikeZariskiSupport_eq :
    instFunLikeZariskiSupport (R := R) (L := L) = Ring.JoyalSupport.instFunLike := by rfl

lemma toFun_eq_coe (d : ZariskiSupport R L) : d.toFun = d := rfl

lemma map_one (d : ZariskiSupport R L) : d 1 = ⊤ :=
  d.map_one'

lemma map_zero (d : ZariskiSupport R L) : d 0 = ⊥ :=
  d.map_zero'

lemma map_mul (d : ZariskiSupport R L) (a b : R) : d (a * b) = d a ⊓ d b :=
  d.map_mul' a b

lemma map_add_le (d : ZariskiSupport R L) (a b : R) : d (a + b) ≤ d a ⊔ d b :=
  d.map_add_le' a b

lemma map_mul_le_left (d : ZariskiSupport R L) (a b : R) : d (a * b) ≤ d a :=
  d.isJoyalSupport.map_mul_right_le a b

lemma map_mul_le_right (d : ZariskiSupport R L) (a b : R) : d (a * b) ≤ d b :=
  d.isJoyalSupport.map_mul_left_le a b

lemma map_dvd_le (d : ZariskiSupport R L) {a b : R} (h : a ∣ b) : d b ≤ d a := by
  obtain ⟨c, rfl⟩ := h
  exact d.map_mul_le_left a c

@[simp]
lemma map_pow_of_pos (d : ZariskiSupport R L) (a : R) {n : ℕ} (hn : 0 < n) :
    d (a ^ n) = d a := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => exact d.isJoyalSupport.map_pow_succ a k

lemma map_le_pow (d : ZariskiSupport R L) (a : R) (n : ℕ) : d a ≤ d (a ^ n) := by
  cases n with
  | zero => simp
  | succ k => rw [map_pow_of_pos d a (Nat.succ_pos k)]

lemma map_finset_sum_le {ι : Type*} (d : ZariskiSupport R L) (s : Finset ι) (f : ι → R) :
    d (∑ i ∈ s, f i) ≤ s.sup fun i ↦ d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (d.map_add_le _ _).trans (sup_le_sup_left ih _)

/-- Every element in the radical of `listIdeal α` maps below the finite join of `d` on `α`. -/
theorem map_le_sup_of_mem_radical (d : ZariskiSupport R L) (α : List R) {x : R}
    (hx : x ∈ (ZariskiLattice.listIdeal α).radical) :
    d x ≤ Finset.univ.sup fun i : Fin α.length ↦ d α[i] := by
  have himg : (fun i : Fin α.length ↦ α[i]) ''
      ((Finset.univ : Finset (Fin α.length)) : Set (Fin α.length)) = {r : R | r ∈ α} := by
    ext r
    simp only [Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_ofPred_eq,
      List.mem_iff_getElem]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.val, y.isLt, hy⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
  rw [ZariskiLattice.listIdeal_def, ← himg] at hx
  exact d.isJoyalSupport.le_finset_sup_of_mem_radical_span Finset.univ
    (fun i : Fin α.length ↦ α[i]) hx

end Basic

end ZariskiSupport

namespace ZariskiLattice

section BasicOpenSupport

variable (R : Type u) [CommSemiring R]

/-- The canonical support map `D : R → ZariskiLattice R`. -/
def basicOpenSupport : ZariskiSupport R (ZariskiLattice R) where
  toFun := basicOpen
  map_one' := basicOpen_one
  map_zero' := basicOpen_zero
  map_mul' := basicOpen_mul
  map_add_le' := basicOpen_add_le

end BasicOpenSupport

section BasicOpenSupportLemmas

variable {R : Type u} [CommSemiring R]

@[simp]
lemma basicOpenSupport_apply (r : R) : basicOpenSupport R r = basicOpen r := by rfl

section Universal

variable {L : Type v} [DistribLattice L] [BoundedOrder L]

/-- Universal bounded-lattice morphism `ZariskiLattice R → L` induced by a support map
`d : ZariskiSupport R L`. -/
def lift (d : ZariskiSupport R L) : BoundedLatticeHom (ZariskiLattice R) L where
  toFun x := Quotient.lift (fun α : List R ↦ Finset.univ.sup fun i : Fin α.length ↦ d α[i])
    (fun α β h ↦ by
      have hrel := (rel_def α β).mp (show Rel α β from h)
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · exact d.map_le_sup_of_mem_radical β (hrel.2 α[i] (List.getElem_mem _))
      · exact d.map_le_sup_of_mem_radical α (hrel.1 β[i] (List.getElem_mem _)))
    x.toQuotient
  map_sup' x y := by
    induction x using inductionOn with | h α =>
    induction y using inductionOn with | h β =>
    rw [ofList_sup]
    change (Finset.univ.sup fun i : Fin (α ++ β).length ↦ d (α ++ β)[i]) =
      (Finset.univ.sup fun i : Fin α.length ↦ d α[i]) ⊔
      (Finset.univ.sup fun i : Fin β.length ↦ d β[i])
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      have hmem : (α ++ β)[i] ∈ α ∨ (α ++ β)[i] ∈ β :=
        List.mem_append.mp (List.getElem_mem (l := α ++ β) i.isLt)
      rcases hmem with ha | hb
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha
        exact (hjeq ▸ Finset.le_sup (f := fun k : Fin α.length ↦ d α[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin α.length))).trans le_sup_left
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hb
        exact (hjeq ▸ Finset.le_sup (f := fun k : Fin β.length ↦ d β[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin β.length))).trans le_sup_right
    · refine sup_le (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · have ha : α[i] ∈ α ++ β := List.mem_append_left β (List.getElem_mem (l := α) i.isLt)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha
        exact hjeq ▸ Finset.le_sup (f := fun k : Fin (α ++ β).length ↦ d (α ++ β)[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin (α ++ β).length))
      · have hb : β[i] ∈ α ++ β := List.mem_append_right α (List.getElem_mem (l := β) i.isLt)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hb
        exact hjeq ▸ Finset.le_sup (f := fun k : Fin (α ++ β).length ↦ d (α ++ β)[k])
          (Finset.mem_univ (⟨j, hj⟩ : Fin (α ++ β).length))
  map_inf' x y := by
    induction x using inductionOn with | h α =>
    induction y using inductionOn with | h β =>
    rw [ofList_inf]
    change (Finset.univ.sup fun i : Fin (listMul α β).length ↦ d (listMul α β)[i]) =
      (Finset.univ.sup fun i : Fin α.length ↦ d α[i]) ⊓
      (Finset.univ.sup fun i : Fin β.length ↦ d β[i])
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      obtain ⟨a, ha, b, hb, hab⟩ :=
        mem_listMul_iff.mp (List.getElem_mem (l := listMul α β) i.isLt)
      change a * b = (listMul α β)[i] at hab
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hb
      change α[(⟨ia, hia⟩ : Fin α.length)] = a at haeq
      change β[(⟨ib, hib⟩ : Fin β.length)] = b at hbeq
      rw [← hab, d.map_mul]
      exact inf_le_inf
        (haeq ▸ Finset.le_sup (f := fun k : Fin α.length ↦ d α[k])
          (Finset.mem_univ (⟨ia, hia⟩ : Fin α.length)))
        (hbeq ▸ Finset.le_sup (f := fun k : Fin β.length ↦ d β[k])
          (Finset.mem_univ (⟨ib, hib⟩ : Fin β.length)))
    · simp only [Finset.sup_inf_distrib_right, Finset.sup_inf_distrib_left]
      refine Finset.sup_le fun ib _ ↦ Finset.sup_le fun ia _ ↦ ?_
      have hmem : α[ia] * β[ib] ∈ listMul α β :=
        mem_listMul_iff.mpr ⟨α[ia], List.getElem_mem (l := α) ia.isLt,
          β[ib], List.getElem_mem (l := β) ib.isLt, rfl⟩
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      change (listMul α β)[(⟨k, hk⟩ : Fin (listMul α β).length)] = α[ia] * β[ib] at hkeq
      rw [← d.map_mul, ← hkeq]
      exact Finset.le_sup (f := fun j : Fin (listMul α β).length ↦ d (listMul α β)[j])
        (Finset.mem_univ (⟨k, hk⟩ : Fin (listMul α β).length))
  map_top' := by
    rw [top_def]
    change (Finset.univ.sup fun i : Fin ([1] : List R).length ↦ d ([1] : List R)[i]) = ⊤
    simp
  map_bot' := by
    rw [bot_def]
    change (Finset.univ.sup fun i : Fin ([] : List R).length ↦ d ([] : List R)[i]) = ⊥
    simp

@[simp]
lemma lift_ofList (d : ZariskiSupport R L) (α : List R) :
    lift d (ofList α) = Finset.univ.sup fun i : Fin α.length ↦ d α[i] := by rfl

@[simp]
lemma lift_basicOpen (d : ZariskiSupport R L) (r : R) :
    lift d (basicOpen r) = d r := by
  rw [basicOpen_def, lift_ofList]
  simp

/-- Uniqueness of the bounded lattice morphism extending a support map `d : ZariskiSupport R L`. -/
theorem lift_unique (d : ZariskiSupport R L) (φ : BoundedLatticeHom (ZariskiLattice R) L)
    (hφ : ∀ r : R, φ (basicOpen r) = d r) : φ = lift d := by
  ext x
  induction x using inductionOn with | h α =>
  nth_rw 1 [ofList_eq_finset_sup]
  rw [map_finset_sup, lift_ofList]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact hφ α[i]

section Equiv

variable (R) (L)

/-- Joyal's universal equivalence between bounded lattice morphisms out of `ZariskiLattice R`
and support maps out of `R`. -/
def universalEquiv :
    BoundedLatticeHom (ZariskiLattice R) L ≃ ZariskiSupport R L where
  toFun φ :=
    { toFun := fun r ↦ φ (basicOpen r)
      map_one' := by simp
      map_zero' := by simp
      map_mul' := fun a b ↦ by simp
      map_add_le' := fun a b ↦ by
        calc
          φ (basicOpen (a + b)) ≤ φ (basicOpen a ⊔ basicOpen b) :=
            OrderHomClass.mono φ (basicOpen_add_le a b)
          _ = φ (basicOpen a) ⊔ φ (basicOpen b) := map_sup φ _ _ }
  invFun := lift
  left_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm
  right_inv d := by
    ext r
    simp

end Equiv

@[simp]
lemma universalEquiv_apply (φ : BoundedLatticeHom (ZariskiLattice R) L) (r : R) :
    universalEquiv R L φ r = φ (basicOpen r) := by rfl

@[simp]
lemma universalEquiv_symm_apply (d : ZariskiSupport R L) :
    (universalEquiv R L).symm d = lift d := by rfl

end Universal

end BasicOpenSupportLemmas

/-- The identity bounded lattice endomorphism on `ZariskiLattice R` coincides with the universal
lift of `basicOpenSupport R`. -/
theorem id_eq_lift_basicOpen (R : Type u) [CommSemiring R] :
    BoundedLatticeHom.id (ZariskiLattice R) = lift (basicOpenSupport R) :=
  lift_unique (basicOpenSupport R) (BoundedLatticeHom.id (ZariskiLattice R)) fun _ ↦ rfl

section BasicOpenSupportFinSup

variable {R : Type u} [CommSemiring R]

/-- Every element of `ZariskiLattice R` equals a finite join of basic opens in `basicOpenSet R`. -/
theorem exists_fin_sup_basicOpen (x : ZariskiLattice R) :
    ∃ (n : ℕ) (b : Fin n → ↥(basicOpenSet R)),
      (Finset.univ.sup fun i ↦ (b i : ZariskiLattice R)) = x := by
  induction x using inductionOn with | h α =>
  refine ⟨α.length, fun i ↦ ⟨basicOpen α[i], basicOpen_mem_basicOpenSet α[i]⟩, ?_⟩
  exact (ofList_eq_finset_sup α).symm

end BasicOpenSupportFinSup

/-- The subset `ZariskiLattice.basicOpenSet R` is a lattice basis of `ZariskiLattice R`. -/
instance instIsLatticeBasisBasicOpenSet (R : Type u) [CommSemiring R] :
    Order.IsLatticeBasis (basicOpenSet R) where
  top_mem := top_mem_basicOpenSet
  inf_mem _ _ ha hb := inf_mem_basicOpenSet ha hb
  exists_sup_eq := exists_fin_sup_basicOpen

section Functoriality

variable {R : Type u} [CommSemiring R] {S : Type v} [CommSemiring S] {T : Type w} [CommSemiring T]

/-- Functorial action of a semiring homomorphism `f : R →+* S` on `ZariskiLattice`. -/
def mapHom (f : R →+* S) : BoundedLatticeHom (ZariskiLattice R) (ZariskiLattice S) :=
  lift ((basicOpenSupport S).compRingHom f)

@[simp]
lemma mapHom_basicOpen (f : R →+* S) (r : R) :
    mapHom f (basicOpen r) = basicOpen (f r) :=
  lift_basicOpen _ r

@[simp]
lemma mapHom_id : mapHom (RingHom.id R) = BoundedLatticeHom.id (ZariskiLattice R) := by
  symm
  refine lift_unique _ _ fun r ↦ ?_
  rfl

@[simp]
lemma mapHom_comp (g : S →+* T) (f : R →+* S) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  symm
  refine lift_unique _ ((mapHom g).comp (mapHom f)) fun r ↦ ?_
  simp only [BoundedLatticeHom.comp_apply, mapHom_basicOpen]
  rfl

end Functoriality

end ZariskiLattice

end RingTheory
