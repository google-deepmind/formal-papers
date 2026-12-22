module

public import PaperLib.Order.MultiplicativeLattice.Basic

/-!
# Quantale Homomorphisms and Quantic Nuclei

This module develops multiplicative lattice (quantale) homomorphisms and quantic nuclei in the
sense of Niefield--Rosenthal and Banaschewski--Harting, including the quotient multiplicative
lattice on the fixed-point set of a quantic nucleus, the canonical factorization of any surjective
quantale homomorphism, and the frame structure and compactness criterion on fixed points of localic
nuclei.

## Main declarations

- `MultiplicativeLattice.QuantaleHom`, `MultiplicativeLattice.QuantaleIso`: bundled multiplicative
  lattice homomorphisms (preserving arbitrary joins, multiplication, and `⊤`) and isomorphisms.
- `MultiplicativeLattice.QuanticNucleus`: a closure operator $j : L \to L$ satisfying
  $j(a) j(b) \le j(a b)$ (Niefield--Rosenthal).
- `MultiplicativeLattice.QuanticNucleus.Fixed`: the fixed-point subtype $\{x : L \mid j(x) = x\}$
  equipped with its complete lattice, commutative monoid ($a \odot b = j(a b)$), quantale, and
  `MultiplicativeLattice.IsIntegral` instances.
- `MultiplicativeLattice.QuanticNucleus.toFixedHom`: the canonical surjective multiplicative
  lattice homomorphism $j : L \to L_j$.
- `MultiplicativeLattice.QuanticNucleus.ofSurjectiveHom`,
  `MultiplicativeLattice.QuanticNucleus.fixedIsoOfSurjective`: every surjective multiplicative
  lattice homomorphism $\phi : L \to L'$ factors up to multiplicative lattice isomorphism through
  the quantic nucleus $j_\phi = \phi_* \circ \phi$.
- `MultiplicativeLattice.QuanticNucleus.Fixed.frameOfLocalic`,
  `MultiplicativeLattice.QuanticNucleus.Fixed.isCompactElement_top_of_reflects_top`: frame
  structure and Banaschewski--Harting compactness on fixed points of localic / multiplicative
  nuclei.

## References

* Themba Dube, Amartya Goswami, *On $z$-elements of multiplicative lattices*, arXiv:2405.11670
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Quantale

namespace MultiplicativeLattice

section Hom

/-- A *multiplicative lattice homomorphism* (quantale homomorphism) between multiplicative lattices
preserves arbitrary joins (`sSup`), multiplication (`*`), and `⊤`. -/
structure QuantaleHom (L L' : Type*)
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L'] where
  /-- The underlying map. -/
  toFun : L → L'
  /-- Preservation of arbitrary joins. -/
  map_sSup' : ∀ s : Set L, toFun (sSup s) = sSup (toFun '' s)
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : L, toFun (a * b) = toFun a * toFun b
  /-- Preservation of top (unit). -/
  map_top' : toFun ⊤ = ⊤

namespace QuantaleHom

variable {L L' : Type*}
  [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']

/-- Coercion of a `QuantaleHom` to its underlying function. -/
instance : FunLike (QuantaleHom L L') L L' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `QuantaleHom`. -/
@[ext]
theorem ext {f g : QuantaleHom L L'} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Preservation of arbitrary joins. -/
theorem map_sSup (f : QuantaleHom L L') (s : Set L) : f (sSup s) = sSup (f '' s) :=
  f.map_sSup' s

/-- Preservation of multiplication. -/
@[simp, grind =]
theorem map_mul (f : QuantaleHom L L') (a b : L) : f (a * b) = f a * f b :=
  f.map_mul' a b

/-- Preservation of the top element. -/
@[simp, grind =]
theorem map_top (f : QuantaleHom L L') : f ⊤ = ⊤ := f.map_top'

/-- Preservation of the multiplicative identity `1`. -/
theorem map_one (f : QuantaleHom L L') : f 1 = 1 := by
  rw [one_eq_top, one_eq_top, map_top]

/-- Preservation of binary joins. -/
@[simp, grind =]
theorem map_sup (f : QuantaleHom L L') (a b : L) : f (a ⊔ b) = f a ⊔ f b := by
  have h := f.map_sSup {a, b}
  simpa [sSup_pair, Set.image_pair] using h

/-- Preservation of the bottom element. -/
@[simp, grind =]
theorem map_bot (f : QuantaleHom L L') : f ⊥ = ⊥ := by
  have h := f.map_sSup ∅
  simpa using h

/-- Every `QuantaleHom` is monotone. -/
theorem monotone (f : QuantaleHom L L') : Monotone f := by
  intro a b hab
  have h := f.map_sup a b
  rw [sup_eq_right.mpr hab] at h
  exact le_sup_left.trans_eq h.symm

/-- The canonical right adjoint $\phi_*(y) = \bigvee \{x \in L \mid \phi(x) \le y\}$ of a
`QuantaleHom`. -/
def rightAdjoint (f : QuantaleHom L L') (y : L') : L :=
  sSup {x : L | f x ≤ y}

/-- Definitional unfolding of `QuantaleHom.rightAdjoint`. -/
theorem rightAdjoint_def (f : QuantaleHom L L') (y : L') :
    f.rightAdjoint y = sSup {x : L | f x ≤ y} := rfl

/-- `f` and `f.rightAdjoint` form a Galois connection. -/
theorem galoisConnection_rightAdjoint (f : QuantaleHom L L') :
    GaloisConnection f f.rightAdjoint := by
  intro x y
  constructor
  · intro h
    exact le_sSup h
  · intro h
    calc
      f x ≤ f (f.rightAdjoint y) := f.monotone h
      _ = sSup (f '' {z : L | f z ≤ y}) := f.map_sSup _
      _ ≤ y := sSup_le fun _ ⟨_, hz, hEq⟩ ↦ hEq ▸ hz

/-- If `f` is surjective, then `f (f.rightAdjoint y) = y` for all `y`. -/
theorem apply_rightAdjoint_of_surjective {f : QuantaleHom L L'}
    (hf : Function.Surjective f) (y : L') : f (f.rightAdjoint y) = y := by
  apply le_antisymm
  · exact f.galoisConnection_rightAdjoint.l_u_le y
  · obtain ⟨x, rfl⟩ := hf y
    exact f.monotone (f.galoisConnection_rightAdjoint.le_u_l x)

end QuantaleHom

/-- A *multiplicative lattice isomorphism* (quantale isomorphism) is an order isomorphism that also
preserves multiplication. -/
structure QuantaleIso (L L' : Type*)
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L'] where
  /-- The underlying order isomorphism. -/
  toOrderIso : L ≃o L'
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : L, toOrderIso (a * b) = toOrderIso a * toOrderIso b

namespace QuantaleIso

variable {L L' : Type*}
  [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']

/-- Coercion of a `QuantaleIso` to its underlying function. -/
instance : FunLike (QuantaleIso L L') L L' where
  coe e := e.toOrderIso
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr
    exact DFunLike.coe_injective h

/-- Extensionality for `QuantaleIso`. -/
@[ext]
theorem ext {e₁ e₂ : QuantaleIso L L'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Preservation of multiplication by a `QuantaleIso`. -/
@[simp, grind =]
theorem map_mul (e : QuantaleIso L L') (a b : L) : e (a * b) = e a * e b := e.map_mul' a b

/-- Order equivalence of a `QuantaleIso`. -/
@[simp, grind =]
theorem map_le_map_iff (e : QuantaleIso L L') {a b : L} : e a ≤ e b ↔ a ≤ b :=
  e.toOrderIso.le_iff_le

end QuantaleIso

end Hom

section QuanticNucleus

/-- A *quantic nucleus* on a multiplicative lattice $L$ (Niefield–Rosenthal) is a closure operator
$j : L \to L$ satisfying $j(a) j(b) \le j(a b)$ for all $a, b \in L$. -/
structure QuanticNucleus (L : Type*)
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L] where
  /-- The underlying closure map. -/
  toFun : L → L
  /-- Monotonicity: $a \le b \implies j(a) \le j(b)$. -/
  monotone' : Monotone toFun
  /-- Extensivity: $a \le j(a)$. -/
  le_apply' : ∀ a : L, a ≤ toFun a
  /-- Idempotence: $j(j(a)) = j(a)$. -/
  idempotent' : ∀ a : L, toFun (toFun a) = toFun a
  /-- Submultiplicativity: $j(a) j(b) \le j(a b)$. -/
  mul_le' : ∀ a b : L, toFun a * toFun b ≤ toFun (a * b)

namespace QuanticNucleus

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Coercion of a `QuanticNucleus` to its underlying closure map. -/
instance : FunLike (QuanticNucleus L) L L where
  coe j := j.toFun
  coe_injective j₁ j₂ h := by cases j₁; cases j₂; congr

/-- Extensionality for quantic nuclei. -/
@[ext]
theorem ext {j₁ j₂ : QuanticNucleus L} (h : ∀ a, j₁ a = j₂ a) : j₁ = j₂ := DFunLike.ext j₁ j₂ h

/-- Monotonicity of a quantic nucleus. -/
theorem monotone (j : QuanticNucleus L) : Monotone j := j.monotone'

/-- Extensivity of a quantic nucleus: $a \le j(a)$. -/
theorem le_apply (j : QuanticNucleus L) (a : L) : a ≤ j a := j.le_apply' a

/-- Idempotence of a quantic nucleus: $j(j(a)) = j(a)$. -/
@[simp, grind =]
theorem idempotent (j : QuanticNucleus L) (a : L) : j (j a) = j a := j.idempotent' a

/-- Submultiplicativity of a quantic nucleus: $j(a) j(b) \le j(a b)$. -/
theorem mul_le (j : QuanticNucleus L) (a b : L) : j a * j b ≤ j (a * b) := j.mul_le' a b

/-- Every quantic nucleus fixes $\top$. -/
@[simp, grind =]
theorem map_top (j : QuanticNucleus L) : j ⊤ = ⊤ := top_unique (j.le_apply ⊤)

/-- For a $j$-fixed element $y$, $j(x) \le y \iff x \le y$. -/
theorem apply_le_iff (j : QuanticNucleus L) {x y : L} (hy : j y = y) : j x ≤ y ↔ x ≤ y :=
  ⟨fun h ↦ (j.le_apply x).trans h, fun h ↦ hy ▸ j.monotone h⟩

/-- Quantic nucleus identity $j(a \cdot j(b)) = j(a b)$. -/
theorem map_mul_right (j : QuanticNucleus L) (a b : L) : j (a * j b) = j (a * b) := by
  apply le_antisymm
  · rw [j.apply_le_iff (j.idempotent (a * b))]
    exact (mul_le_mul_left (j.le_apply a) (j b)).trans (j.mul_le a b)
  · exact j.monotone (mul_le_mul_right (j.le_apply b) a)

/-- Quantic nucleus identity $j(j(a) \cdot b) = j(a b)$. -/
theorem map_mul_left (j : QuanticNucleus L) (a b : L) : j (j a * b) = j (a * b) := by
  rw [mul_comm (j a) b, j.map_mul_right, mul_comm b a]

/-- Quantic nucleus identity $j(j(a) \cdot j(b)) = j(a b)$. -/
theorem map_mul_both (j : QuanticNucleus L) (a b : L) : j (j a * j b) = j (a * b) := by
  rw [j.map_mul_left, j.map_mul_right]

/-- Fixed points of a quantic nucleus are closed under arbitrary meets. -/
theorem map_sInf_fixed (j : QuanticNucleus L) {S : Set L} (hS : ∀ x ∈ S, j x = x) :
    j (sInf S) = sInf S := by
  apply le_antisymm _ (j.le_apply _)
  refine le_sInf fun x hx ↦ ?_
  rw [j.apply_le_iff (hS x hx)]
  exact sInf_le hx

/-- The fixed-point subtype $L_j = \{x \in L \mid j(x) = x\}$ of a quantic nucleus $j$. -/
def Fixed (j : QuanticNucleus L) : Type _ := {x : L // j x = x}

namespace Fixed

variable {j : QuanticNucleus L}

/-- Coercion from `j.Fixed` to `L`. -/
def val (x : j.Fixed) : L := Subtype.val x

/-- Membership property of `x.val`. -/
@[simp, grind =]
theorem map_val (x : j.Fixed) : j x.val = x.val := x.property

/-- Extensionality for `j.Fixed`. -/
@[ext]
theorem ext {x y : j.Fixed} (h : x.val = y.val) : x = y := Subtype.ext h

instance : PartialOrder j.Fixed := inferInstanceAs (PartialOrder {x : L // j x = x})

/-- Order comparison on `j.Fixed` is inherited from `L`. -/
@[simp, grind =]
theorem le_iff {x y : j.Fixed} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Constructor mapping any $a \in L$ to $j(a) \in L_j$. -/
def mkApply (j : QuanticNucleus L) (a : L) : j.Fixed := ⟨j a, j.idempotent a⟩

@[simp, grind =]
theorem val_mkApply (j : QuanticNucleus L) (a : L) : (mkApply j a).val = j a := rfl

instance : CompleteLattice j.Fixed where
  sup x y := mkApply j (x.val ⊔ y.val)
  le_sup_left x y := le_sup_left.trans (j.le_apply _)
  le_sup_right x y := le_sup_right.trans (j.le_apply _)
  sup_le x y z hx hy := (j.apply_le_iff z.map_val).mpr (sup_le hx hy)
  inf x y := ⟨x.val ⊓ y.val, by
    apply le_antisymm _ (j.le_apply _)
    exact le_inf ((j.apply_le_iff x.map_val).mpr inf_le_left)
      ((j.apply_le_iff y.map_val).mpr inf_le_right)⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  sSup S := mkApply j (sSup (val '' S))
  isLUB_sSup S := by
    refine ⟨fun x hx ↦ (le_sSup (Set.mem_image_of_mem val hx)).trans (j.le_apply _), fun z hz ↦ ?_⟩
    exact (j.apply_le_iff z.map_val).mpr (sSup_le fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hz hx)
  sInf S := ⟨sInf (val '' S), j.map_sInf_fixed fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ x.map_val⟩
  isGLB_sInf S :=
    ⟨fun x hx ↦ sInf_le (Set.mem_image_of_mem val hx),
      fun z hz ↦ le_sInf fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hz hx⟩
  top := ⟨⊤, j.map_top⟩
  le_top _ := le_top
  bot := mkApply j ⊥
  bot_le x := (j.apply_le_iff x.map_val).mpr bot_le

@[simp, grind =]
theorem val_sup (x y : j.Fixed) : (x ⊔ y).val = j (x.val ⊔ y.val) := rfl

@[simp, grind =]
theorem val_inf (x y : j.Fixed) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp, grind =]
theorem val_top : (⊤ : j.Fixed).val = ⊤ := rfl

@[simp, grind =]
theorem val_bot : (⊥ : j.Fixed).val = j ⊥ := rfl

theorem val_sSup (S : Set j.Fixed) : (sSup S).val = j (sSup (val '' S)) := rfl

theorem val_sInf (S : Set j.Fixed) : (sInf S).val = sInf (val '' S) := rfl

/-- The quotient multiplication $a \odot b = j(a b)$ on the fixed points of a quantic nucleus. -/
instance : CommMonoid j.Fixed where
  mul x y := mkApply j (x.val * y.val)
  mul_assoc x y z := by
    ext
    change j (j (x.val * y.val) * z.val) = j (x.val * j (y.val * z.val))
    rw [j.map_mul_left, j.map_mul_right, mul_assoc]
  one := ⊤
  one_mul x := by
    ext
    change j (⊤ * x.val) = x.val
    rw [top_mul, x.map_val]
  mul_one x := by
    ext
    change j (x.val * ⊤) = x.val
    rw [mul_top, x.map_val]
  mul_comm x y := by
    ext
    change j (x.val * y.val) = j (y.val * x.val)
    rw [mul_comm]

@[simp, grind =]
theorem val_mul (x y : j.Fixed) : (x * y).val = j (x.val * y.val) := rfl

private theorem fixed_mul_sSup_distrib (x : j.Fixed) (S : Set j.Fixed) :
    x * sSup S = ⨆ y ∈ S, x * y := by
  ext
  change j (x.val * j (sSup (val '' S))) =
    j (sSup (val '' Set.range fun y : j.Fixed ↦ ⨆ (_ : y ∈ S), x * y))
  rw [j.map_mul_right, mul_sSup_distrib]
  apply le_antisymm
  · rw [j.apply_le_iff (j.idempotent _)]
    refine iSup₂_le fun a ha ↦ ?_
    obtain ⟨y, hyS, rfl⟩ := ha
    have hmem : (⨆ (_ : y ∈ S), x * y).val ∈
        val '' Set.range (fun z : j.Fixed ↦ ⨆ (_ : z ∈ S), x * z) :=
      Set.mem_image_of_mem val ⟨y, rfl⟩
    have hEq : (⨆ (_ : y ∈ S), x * y).val = j (x.val * y.val) := by simp [hyS]
    calc
      x.val * y.val ≤ j (x.val * y.val) := j.le_apply _
      _ = (⨆ (_ : y ∈ S), x * y).val := hEq.symm
      _ ≤ sSup (val '' Set.range fun z : j.Fixed ↦ ⨆ (_ : z ∈ S), x * z) := le_sSup hmem
      _ ≤ j _ := j.le_apply _
  · rw [j.apply_le_iff (j.idempotent _)]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    by_cases hyS : y ∈ S
    · have hEq : (⨆ (_ : y ∈ S), x * y).val = j (x.val * y.val) := by simp [hyS]
      rw [hEq, j.apply_le_iff (j.idempotent _)]
      exact (le_biSup (fun a : L ↦ x.val * a) (Set.mem_image_of_mem val hyS)).trans (j.le_apply _)
    · have hEq : (⨆ (_ : y ∈ S), x * y).val = j ⊥ := by simp [hyS]
      rw [hEq, j.apply_le_iff (j.idempotent _)]
      exact bot_le

/-- The fixed-point lattice $L_j$ of a quantic nucleus is a quantale under $a \odot b = j(a b)$. -/
instance : IsQuantale j.Fixed where
  mul_sSup_distrib := fixed_mul_sSup_distrib
  sSup_mul_distrib S x := by
    have h := fixed_mul_sSup_distrib x S
    rw [mul_comm] at h
    simpa only [mul_comm x] using h

/-- **Niefield–Rosenthal Theorem 2.1 (part 1)**: the fixed-point set $L_j$ of a quantic nucleus $j$
is an integral multiplicative lattice with product $a \odot b = j(a b)$. -/
instance instIsIntegral : IsIntegral j.Fixed where
  one_eq_top := rfl

end Fixed

/-- The canonical surjective multiplicative lattice homomorphism $j : L \to L_j$. -/
def toFixedHom (j : QuanticNucleus L) : QuantaleHom L j.Fixed where
  toFun := Fixed.mkApply j
  map_sSup' S := by
    ext
    change j (sSup S) = j (sSup (Fixed.val '' (Fixed.mkApply j '' S)))
    apply le_antisymm
    · rw [j.apply_le_iff (j.idempotent _)]
      refine sSup_le fun x hx ↦ ?_
      have hmem : (Fixed.mkApply j x).val ∈ Fixed.val '' (Fixed.mkApply j '' S) :=
        Set.mem_image_of_mem Fixed.val (Set.mem_image_of_mem (Fixed.mkApply j) hx)
      exact (j.le_apply x).trans ((le_sSup hmem).trans (j.le_apply _))
    · rw [j.apply_le_iff (j.idempotent _)]
      refine sSup_le ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact j.monotone (le_sSup hx)
  map_mul' a b := by
    ext
    change j (a * b) = j (j a * j b)
    exact (j.map_mul_both a b).symm
  map_top' := by
    ext
    exact j.map_top

@[simp, grind =]
theorem toFixedHom_apply (j : QuanticNucleus L) (a : L) :
    (j.toFixedHom a).val = j a := rfl

/-- The canonical homomorphism $j : L \to L_j$ is surjective. -/
theorem toFixedHom_surjective (j : QuanticNucleus L) : Function.Surjective j.toFixedHom :=
  fun x ↦ ⟨x.val, by ext; exact x.map_val⟩

/-- Given a surjective multiplicative lattice homomorphism $\phi : L \to L'$, the composite
$j_\phi = \phi_* \circ \phi : L \to L$ is a quantic nucleus on $L$. -/
def ofSurjectiveHom {L' : Type*}
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']
    (φ : QuantaleHom L L') : QuanticNucleus L where
  toFun a := φ.rightAdjoint (φ a)
  monotone' := φ.galoisConnection_rightAdjoint.monotone_u.comp φ.monotone
  le_apply' := φ.galoisConnection_rightAdjoint.le_u_l
  idempotent' a := by
    apply le_antisymm
    · exact φ.galoisConnection_rightAdjoint.monotone_u
        (φ.galoisConnection_rightAdjoint.l_u_le (φ a))
    · exact φ.galoisConnection_rightAdjoint.le_u_l _
  mul_le' a b := by
    rw [← φ.galoisConnection_rightAdjoint]
    rw [φ.map_mul, φ.map_mul]
    exact mul_le_mul' (φ.galoisConnection_rightAdjoint.l_u_le (φ a))
      (φ.galoisConnection_rightAdjoint.l_u_le (φ b))

@[simp, grind =]
theorem ofSurjectiveHom_apply {L' : Type*}
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']
    (φ : QuantaleHom L L') (a : L) :
    ofSurjectiveHom φ a = φ.rightAdjoint (φ a) := rfl

/-- **Niefield–Rosenthal Theorem 2.1 (part 2)**: every surjective multiplicative lattice
homomorphism $\phi : L \to L'$ factors as the canonical projection $j_\phi : L \to L_{j_\phi}$
followed by a multiplicative lattice isomorphism $L_{j_\phi} \cong L'$. -/
def fixedIsoOfSurjective {L' : Type*}
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']
    (φ : QuantaleHom L L') (hφ : Function.Surjective φ) :
    QuantaleIso (ofSurjectiveHom φ).Fixed L' where
  toOrderIso :=
    { toFun := fun x ↦ φ x.val
      invFun := fun y ↦ ⟨φ.rightAdjoint y, by
        change φ.rightAdjoint (φ (φ.rightAdjoint y)) = φ.rightAdjoint y
        rw [φ.apply_rightAdjoint_of_surjective hφ]⟩
      left_inv := fun x ↦ by
        ext
        exact x.map_val
      right_inv := fun y ↦ φ.apply_rightAdjoint_of_surjective hφ y
      map_rel_iff' := fun {x y} ↦ by
        constructor
        · intro h
          have hx : x.val = φ.rightAdjoint (φ x.val) := x.map_val.symm
          have hy : y.val = φ.rightAdjoint (φ y.val) := y.map_val.symm
          change x.val ≤ y.val
          rw [hx, hy]
          exact φ.galoisConnection_rightAdjoint.monotone_u h
        · intro h
          exact φ.monotone h }
  map_mul' x y := by
    change φ (φ.rightAdjoint (φ (x.val * y.val))) = φ x.val * φ y.val
    rw [φ.apply_rightAdjoint_of_surjective hφ, φ.map_mul]

/-- The factorization $\phi = e \circ j_\phi$ for a surjective multiplicative lattice
homomorphism $\phi$. -/
theorem fixedIsoOfSurjective_comp_toFixedHom {L' : Type*}
    [CommMonoid L'] [CompleteLattice L'] [IsQuantale L'] [IsIntegral L']
    (φ : QuantaleHom L L') (hφ : Function.Surjective φ) (a : L) :
    fixedIsoOfSurjective φ hφ ((ofSurjectiveHom φ).toFixedHom a) = φ a :=
  φ.apply_rightAdjoint_of_surjective hφ (φ a)

/-- If a quantic nucleus $j$ satisfies the localic condition $j(a b) = j(a) \wedge j(b)$, then
multiplication on $L_j$ coincides with binary meet $\wedge$, making $L_j$ a frame. -/
theorem Fixed.mul_eq_inf_of_localic (j : QuanticNucleus L)
    (hloc : ∀ a b : L, j (a * b) = j a ⊓ j b) (x y : j.Fixed) :
    x * y = x ⊓ y := by
  ext
  change j (x.val * y.val) = x.val ⊓ y.val
  rw [hloc, x.map_val, y.map_val]

/-- For a localic quantic nucleus $j$ ($j(a b) = j(a) \wedge j(b)$), the fixed-point lattice
$L_j$ is a frame (`Order.Frame`). -/
@[instance_reducible]
def Fixed.frameOfLocalic (j : QuanticNucleus L)
    (hloc : ∀ a b : L, j (a * b) = j a ⊓ j b) : Order.Frame j.Fixed :=
  Order.Frame.ofMinimalAxioms {
    inf_sSup_le_iSup_inf x S := by
      rw [← Fixed.mul_eq_inf_of_localic j hloc, mul_sSup_distrib]
      refine iSup₂_le fun y hy ↦ ?_
      rw [Fixed.mul_eq_inf_of_localic j hloc]
      exact le_biSup (fun b ↦ x ⊓ b) hy
  }

/-- **Banaschewski–Harting compactness criterion**: if $\top \in L$ is compact and the quantic
nucleus $j$ satisfies $j(a) = \top \iff a = \top$, then $\top$ is compact in $L_j$. -/
theorem Fixed.isCompactElement_top_of_reflects_top (j : QuanticNucleus L)
    (htop : IsCompactElement (⊤ : L)) (hrefl : ∀ a : L, j a = ⊤ → a = ⊤) :
    IsCompactElement (⊤ : j.Fixed) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S hSne hSdir hle
  have htop_eq : j (sSup (Fixed.val '' S)) = ⊤ := top_unique hle
  have hsSup_top : sSup (Fixed.val '' S) = ⊤ := hrefl _ htop_eq
  have hdir' : DirectedOn (· ≤ ·) (Fixed.val '' S) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hSdir x hx y hy
    exact ⟨z.val, ⟨z, hz, rfl⟩, hxz, hyz⟩
  rw [isCompactElement_iff_le_of_directed_sSup_le] at htop
  obtain ⟨_, ⟨x, hx, rfl⟩, htx⟩ := htop (Fixed.val '' S) (hSne.image _) hdir' hsSup_top.ge
  exact ⟨x, hx, htx⟩

end QuanticNucleus

end QuanticNucleus

end MultiplicativeLattice
