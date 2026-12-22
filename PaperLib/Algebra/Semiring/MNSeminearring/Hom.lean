module

public import PaperLib.Algebra.Semiring.MNSeminearring.Substructure

/-!
# Homomorphisms, Congruences, and Factor $(m, n)$-Seminearrings

This module develops homomorphisms, monomorphisms, epimorphisms, isomorphisms, congruence
relations, kernel congruences, and quotient (factor) $t$-$(m, n)$-seminearrings for arbitrary
$t$-$(m, n)$-seminearrings $(R, f, g)$:
1. Bundled homomorphisms `PaperLib.MNSeminearringHom` preserving both the $m$-ary addition and the
   $n$-ary multiplication, together with identity, composition (`comp`), monomorphism
   (`IsMonomorphism`), epimorphism (`IsEpimorphism`), and isomorphism (`IsIsomorphism` /
   `PaperLib.MNSeminearringEquiv`).
2. Images of homomorphisms and surjective images of $(m, n)$-ideals:
   `range_isSubseminearring` and `image_isIdeal_of_surjective`.
3. Congruences `PaperLib.MNSeminearringCongruence` (equivalence relations compatible with both
   `add` and `mul`), the kernel congruence `PaperLib.MNSeminearringHom.kerCongruence`, and the
   factor $t$-$(m, n)$-seminearring `PaperLib.MNSeminearringCongruence.quotient` on `ρ.Quotient`
   together with the canonical projection homomorphism `PaperLib.MNSeminearringCongruence.mkHom`
   and universal lifting property.

## Main definitions

- `PaperLib.MNSeminearringHom`, `PaperLib.MNSeminearringHom.id`,
  `PaperLib.MNSeminearringHom.comp`:
  bundled homomorphisms between $t$-$(m, n)$-seminearrings, identity, and composition.
- `PaperLib.MNSeminearringHom.IsMonomorphism`, `PaperLib.MNSeminearringHom.IsEpimorphism`,
  `PaperLib.MNSeminearringHom.IsIsomorphism`, `PaperLib.MNSeminearringEquiv`:
  monomorphisms, epimorphisms, and isomorphisms.
- `PaperLib.MNSeminearringCongruence`, `PaperLib.MNSeminearringHom.kerCongruence`:
  congruence relations and kernel congruences.
- `PaperLib.MNSeminearringCongruence.Quotient`, `PaperLib.MNSeminearringCongruence.quotient`,
  `PaperLib.MNSeminearringCongruence.mkHom`, `PaperLib.MNSeminearringCongruence.lift`:
  the factor $t$-$(m, n)$-seminearring `(R / ρ, f', g')`, canonical quotient projection, and
  universal factorization through the quotient.

## Main results

- `PaperLib.MNSeminearringHom.range_isSubseminearring`:
  the image `Set.range ψ` of a homomorphism is a subseminearring of the codomain.
- `PaperLib.MNSeminearringHom.image_isIdeal_of_surjective`:
  the image `ψ '' I` of an $(m, n)$-ideal under an epimorphism is an $(m, n)$-ideal.
- `PaperLib.MNSeminearringCongruence.lift_unique`,
  `PaperLib.MNSeminearringHom.quotientKerEquivOfSurjective`:
  uniqueness of quotient lifts and the First Isomorphism Theorem.

## References

- G. Crombez, *On $(n, m)$-rings*, Abhandlungen aus dem Mathematischen Seminar der Universität
  Hamburg **37** (1972), 180–199, DOI:10.1007/bf02999695.
- S. N. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Springer, 1981,
  DOI:10.1007/978-1-4613-8130-3.
- H. J. Weinert, *Seminearrings, seminearfields and their semigroup-theoretical background*,
  Semigroup Forum **24** (1982), 231–254, DOI:10.1007/bf02572770.
- U. Hebisch and H. J. Weinert, *Semirings*, World Scientific, 1998, DOI:10.1142/3903.
- J. S. Golan, *Semirings and their Applications*, Springer, 1999,
  DOI:10.1007/978-94-015-9333-5.
* M. S. L. Liedokto, *Structures of $(m,n)$-seminearring*, arXiv:2501.02678 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u v w

section Hom

/-- A *homomorphism* from a $t$-$(m, n)$-seminearring `S₁` on `R₁` to a $t$-$(m, n)$-seminearring
`S₂` on `R₂` is a map `R₁ → R₂` preserving both the $m$-ary addition and the $n$-ary
multiplication. -/
structure MNSeminearringHom {R₁ : Type u} {R₂ : Type v} {m n : ℕ} {t : Fin n}
    (S₁ : MNSeminearring R₁ m n t) (S₂ : MNSeminearring R₂ m n t) where
  /-- The underlying function `R₁ → R₂`. -/
  toFun : R₁ → R₂
  /-- Preservation of the $m$-ary addition `add`. -/
  map_add' : ∀ a : Fin m → R₁, toFun (S₁.add a) = S₂.add (fun i => toFun (a i))
  /-- Preservation of the $n$-ary multiplication `mul`. -/
  map_mul' : ∀ b : Fin n → R₁, toFun (S₁.mul b) = S₂.mul (fun j => toFun (b j))

namespace MNSeminearringHom

variable {R₁ : Type u} {R₂ : Type v} {R₃ : Type w} {m n : ℕ} {t : Fin n}
variable {S₁ : MNSeminearring R₁ m n t} {S₂ : MNSeminearring R₂ m n t}
variable {S₃ : MNSeminearring R₃ m n t}

/-- Coercion of `MNSeminearringHom` to its underlying function. -/
instance instFunLike : FunLike (MNSeminearringHom S₁ S₂) R₁ R₂ where
  coe ψ := ψ.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : R₁ → R₂) (hadd hmul) :
    ((⟨f, hadd, hmul⟩ : MNSeminearringHom S₁ S₂) : R₁ → R₂) = f :=
  rfl

@[simp, grind =]
theorem toFun_eq_coe (ψ : MNSeminearringHom S₁ S₂) : ψ.toFun = ψ :=
  rfl

@[ext]
theorem ext {ψ φ : MNSeminearringHom S₁ S₂} (h : ∀ x, ψ x = φ x) : ψ = φ :=
  DFunLike.ext ψ φ h

/-- Preservation of the $m$-ary addition `add`. -/
@[simp, grind =]
theorem map_add (ψ : MNSeminearringHom S₁ S₂) (a : Fin m → R₁) :
    ψ (S₁.add a) = S₂.add (fun i => ψ (a i)) :=
  ψ.map_add' a

/-- Preservation of the $n$-ary multiplication `mul`. -/
@[simp, grind =]
theorem map_mul (ψ : MNSeminearringHom S₁ S₂) (b : Fin n → R₁) :
    ψ (S₁.mul b) = S₂.mul (fun j => ψ (b j)) :=
  ψ.map_mul' b

/-- The identity homomorphism on a $t$-$(m, n)$-seminearring `S₁`. -/
@[expose] def id (S₁ : MNSeminearring R₁ m n t) : MNSeminearringHom S₁ S₁ where
  toFun := _root_.id
  map_add' := fun _ => rfl
  map_mul' := fun _ => rfl

@[simp, grind =]
theorem id_apply (S₁ : MNSeminearring R₁ m n t) (x : R₁) : id S₁ x = x :=
  rfl

/-- Composition of homomorphisms of $t$-$(m, n)$-seminearrings. -/
@[expose] def comp (φ : MNSeminearringHom S₂ S₃) (ψ : MNSeminearringHom S₁ S₂) :
    MNSeminearringHom S₁ S₃ where
  toFun := φ ∘ ψ
  map_add' := fun a => by simp [Function.comp_apply]
  map_mul' := fun b => by simp [Function.comp_apply]

@[simp, grind =]
theorem comp_apply (φ : MNSeminearringHom S₂ S₃) (ψ : MNSeminearringHom S₁ S₂) (x : R₁) :
    (φ.comp ψ) x = φ (ψ x) :=
  rfl

@[simp]
theorem comp_id (ψ : MNSeminearringHom S₁ S₂) : ψ.comp (id S₁) = ψ :=
  rfl

@[simp]
theorem id_comp (ψ : MNSeminearringHom S₁ S₂) : (id S₂).comp ψ = ψ :=
  rfl

/-- A homomorphism `ψ` is a *monomorphism* if its underlying map is injective. -/
@[expose] def IsMonomorphism (ψ : MNSeminearringHom S₁ S₂) : Prop :=
  Function.Injective ψ

/-- A homomorphism `ψ` is an *epimorphism* if its underlying map is surjective. -/
@[expose] def IsEpimorphism (ψ : MNSeminearringHom S₁ S₂) : Prop :=
  Function.Surjective ψ

/-- A homomorphism `ψ` is an *isomorphism* if its underlying map is bijective. -/
@[expose] def IsIsomorphism (ψ : MNSeminearringHom S₁ S₂) : Prop :=
  Function.Bijective ψ

theorem isMonomorphism_def (ψ : MNSeminearringHom S₁ S₂) :
    ψ.IsMonomorphism ↔ Function.Injective ψ :=
  Iff.rfl

theorem isEpimorphism_def (ψ : MNSeminearringHom S₁ S₂) :
    ψ.IsEpimorphism ↔ Function.Surjective ψ :=
  Iff.rfl

theorem isIsomorphism_def (ψ : MNSeminearringHom S₁ S₂) :
    ψ.IsIsomorphism ↔ Function.Bijective ψ :=
  Iff.rfl

/-- The image `Set.range ψ` of a homomorphism `ψ : S₁ → S₂` is a subseminearring of `S₂`. -/
theorem range_isSubseminearring (ψ : MNSeminearringHom S₁ S₂) :
    S₂.IsSubseminearring (Set.range ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r₀⟩ := S₁.nonempty
    exact ⟨ψ r₀, r₀, rfl⟩
  · intro a ha
    classical
    let r : Fin m → R₁ := fun i => (ha i).choose
    have hr : ∀ i, ψ (r i) = a i := fun i => (ha i).choose_spec
    refine ⟨S₁.add r, ?_⟩
    rw [ψ.map_add]
    congr 1
    funext i
    exact hr i
  · intro b hb
    classical
    let s : Fin n → R₁ := fun j => (hb j).choose
    have hs : ∀ j, ψ (s j) = b j := fun j => (hb j).choose_spec
    refine ⟨S₁.mul s, ?_⟩
    rw [ψ.map_mul]
    congr 1
    funext j
    exact hs j

/-- The image `ψ '' I` of an $(m, n)$-ideal `I` of `S₁` under an epimorphism `ψ : S₁ → S₂` is an
$(m, n)$-ideal of `S₂`. -/
theorem image_isIdeal_of_surjective (ψ : MNSeminearringHom S₁ S₂) (hsurj : ψ.IsEpimorphism)
    {I : Set R₁} (hI : S₁.IsIdeal I) :
    S₂.IsIdeal (ψ '' I) := by
  have hne : (ψ '' I).Nonempty := hI.nonempty.image ψ
  rw [S₂.isIdeal_iff_add_and_absorb hne]
  constructor
  · intro a ha
    classical
    let x : Fin m → R₁ := fun k => (ha k).choose
    have hx_mem : ∀ k, x k ∈ I := fun k => (ha k).choose_spec.1
    have hx_eq : ∀ k, ψ (x k) = a k := fun k => (ha k).choose_spec.2
    refine ⟨S₁.add x, hI.add_mem hx_mem, ?_⟩
    rw [ψ.map_add]
    congr 1
    funext k
    exact hx_eq k
  · intro i b c hc
    classical
    obtain ⟨z, hzI, hzc⟩ := hc
    let y : Fin n → R₁ := fun j => (hsurj (b j)).choose
    have hy : ∀ j, ψ (y j) = b j := fun j => (hsurj (b j)).choose_spec
    refine ⟨S₁.mul (PolyadicOp.replaceAt y i z), hI.mul_replaceAt_mem i y hzI, ?_⟩
    rw [ψ.map_mul]
    congr 1
    ext r
    by_cases hri : r = i
    · subst hri
      simp [PolyadicOp.replaceAt_self, hzc]
    · simp [PolyadicOp.replaceAt_of_ne _ _ hri, hy]

end MNSeminearringHom

/-- A bundled isomorphism between $t$-$(m, n)$-seminearrings `S₁` and `S₂`. -/
structure MNSeminearringEquiv {R₁ : Type u} {R₂ : Type v} {m n : ℕ} {t : Fin n}
    (S₁ : MNSeminearring R₁ m n t) (S₂ : MNSeminearring R₂ m n t) extends R₁ ≃ R₂ where
  /-- Preservation of the $m$-ary addition `add`. -/
  map_add' : ∀ a : Fin m → R₁, toFun (S₁.add a) = S₂.add (fun i => toFun (a i))
  /-- Preservation of the $n$-ary multiplication `mul`. -/
  map_mul' : ∀ b : Fin n → R₁, toFun (S₁.mul b) = S₂.mul (fun j => toFun (b j))

namespace MNSeminearringEquiv

variable {R₁ : Type u} {R₂ : Type v} {m n : ℕ} {t : Fin n}
variable {S₁ : MNSeminearring R₁ m n t} {S₂ : MNSeminearring R₂ m n t}

/-- Coercion of `MNSeminearringEquiv` to its underlying equivalence. -/
instance instEquivLike : EquivLike (MNSeminearringEquiv S₁ S₂) R₁ R₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' f g h₁ h₂ := by
    cases f
    cases g
    congr
    exact Equiv.coe_fn_injective h₁

@[simp, grind =]
theorem coe_toEquiv (e : MNSeminearringEquiv S₁ S₂) : (e.toEquiv : R₁ → R₂) = e :=
  rfl

@[simp, grind =]
theorem coe_mk (e : R₁ ≃ R₂) (hadd hmul) :
    ((⟨e, hadd, hmul⟩ : MNSeminearringEquiv S₁ S₂) : R₁ → R₂) = e :=
  rfl

@[ext]
theorem ext {e₁ e₂ : MNSeminearringEquiv S₁ S₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_add (e : MNSeminearringEquiv S₁ S₂) (a : Fin m → R₁) :
    e (S₁.add a) = S₂.add (fun i => e (a i)) :=
  e.map_add' a

@[simp, grind =]
theorem map_mul (e : MNSeminearringEquiv S₁ S₂) (b : Fin n → R₁) :
    e (S₁.mul b) = S₂.mul (fun j => e (b j)) :=
  e.map_mul' b

/-- View a `MNSeminearringEquiv` as a `MNSeminearringHom`. -/
@[expose] def toHom (e : MNSeminearringEquiv S₁ S₂) : MNSeminearringHom S₁ S₂ where
  toFun := e
  map_add' := e.map_add'
  map_mul' := e.map_mul'

@[simp, grind =]
theorem toHom_apply (e : MNSeminearringEquiv S₁ S₂) (x : R₁) : e.toHom x = e x :=
  rfl

/-- The identity isomorphism on a $t$-$(m, n)$-seminearring. -/
@[expose] def refl (S₁ : MNSeminearring R₁ m n t) : MNSeminearringEquiv S₁ S₁ where
  toEquiv := Equiv.refl R₁
  map_add' := fun _ => rfl
  map_mul' := fun _ => rfl

@[simp, grind =]
theorem refl_apply (S₁ : MNSeminearring R₁ m n t) (x : R₁) : refl S₁ x = x :=
  rfl

/-- Composition of two $t$-$(m, n)$-seminearring isomorphisms. -/
@[expose] def trans {R₃ : Type w} {S₃ : MNSeminearring R₃ m n t}
    (e₁ : MNSeminearringEquiv S₁ S₂) (e₂ : MNSeminearringEquiv S₂ S₃) :
    MNSeminearringEquiv S₁ S₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_add' a := by
    change e₂ (e₁ (S₁.add a)) = S₃.add (fun i => e₂ (e₁ (a i)))
    rw [e₁.map_add, e₂.map_add]
  map_mul' b := by
    change e₂ (e₁ (S₁.mul b)) = S₃.mul (fun j => e₂ (e₁ (b j)))
    rw [e₁.map_mul, e₂.map_mul]

@[simp, grind =]
theorem trans_apply {R₃ : Type w} {S₃ : MNSeminearring R₃ m n t}
    (e₁ : MNSeminearringEquiv S₁ S₂) (e₂ : MNSeminearringEquiv S₂ S₃) (x : R₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  rfl

/-- The inverse of a $t$-$(m, n)$-seminearring isomorphism is again an isomorphism. -/
@[expose] def symm (e : MNSeminearringEquiv S₁ S₂) : MNSeminearringEquiv S₂ S₁ where
  toEquiv := e.toEquiv.symm
  map_add' a := by
    apply e.toEquiv.injective
    have hL : e.toEquiv (e.toEquiv.symm (S₂.add a)) = S₂.add a := e.toEquiv.apply_symm_apply _
    have hR : e.toEquiv (S₁.add fun i => e.toEquiv.symm (a i)) = S₂.add a := by
      rw [e.coe_toEquiv, e.map_add]
      congr 1
      funext i
      rw [← e.coe_toEquiv, e.toEquiv.apply_symm_apply]
    exact hL.trans hR.symm
  map_mul' b := by
    apply e.toEquiv.injective
    have hL : e.toEquiv (e.toEquiv.symm (S₂.mul b)) = S₂.mul b := e.toEquiv.apply_symm_apply _
    have hR : e.toEquiv (S₁.mul fun j => e.toEquiv.symm (b j)) = S₂.mul b := by
      rw [e.coe_toEquiv, e.map_mul]
      congr 1
      funext j
      rw [← e.coe_toEquiv, e.toEquiv.apply_symm_apply]
    exact hL.trans hR.symm

@[simp, grind =]
theorem symm_apply_apply (e : MNSeminearringEquiv S₁ S₂) (x : R₁) : e.symm (e x) = x :=
  e.left_inv x

@[simp, grind =]
theorem apply_symm_apply (e : MNSeminearringEquiv S₁ S₂) (y : R₂) : e (e.symm y) = y :=
  e.right_inv y

/-- Construct a bundled isomorphism from a bijective homomorphism. -/
@[expose] noncomputable def ofBijective (ψ : MNSeminearringHom S₁ S₂) (h : ψ.IsIsomorphism) :
    MNSeminearringEquiv S₁ S₂ where
  toEquiv := Equiv.ofBijective ψ h
  map_add' := ψ.map_add'
  map_mul' := ψ.map_mul'

@[simp, grind =]
theorem ofBijective_apply (ψ : MNSeminearringHom S₁ S₂) (h : ψ.IsIsomorphism) (x : R₁) :
    ofBijective ψ h x = ψ x :=
  rfl

end MNSeminearringEquiv

end Hom

section Congruence

/-- A *congruence relation* on a $t$-$(m, n)$-seminearring `S` is an equivalence relation `r` on
`R` compatible with both the $m$-ary addition `S.add` and the $n$-ary multiplication `S.mul`. -/
structure MNSeminearringCongruence {R : Type u} {m n : ℕ} {t : Fin n}
    (S : MNSeminearring R m n t) extends Setoid R where
  /-- Compatibility with the $m$-ary addition `S.add`. -/
  add_compat : ∀ {a b : Fin m → R}, (∀ i, r (a i) (b i)) → r (S.add a) (S.add b)
  /-- Compatibility with the $n$-ary multiplication `S.mul`. -/
  mul_compat : ∀ {c d : Fin n → R}, (∀ j, r (c j) (d j)) → r (S.mul c) (S.mul d)

namespace MNSeminearringCongruence

variable {R : Type u} {R₂ : Type v} {m n : ℕ} {t : Fin n}
variable {S : MNSeminearring R m n t} {S₂ : MNSeminearring R₂ m n t}

/-- Extensionality for congruences: two congruences are equal iff their underlying relations agree.
-/
@[ext]
theorem ext {ρ₁ ρ₂ : MNSeminearringCongruence S} (h : ∀ x y, ρ₁.r x y ↔ ρ₂.r x y) :
    ρ₁ = ρ₂ := by
  rcases ρ₁ with ⟨⟨r₁, e₁⟩, a₁, m₁⟩
  rcases ρ₂ with ⟨⟨r₂, e₂⟩, a₂, m₂⟩
  have hrel : r₁ = r₂ := by
    funext x y
    exact propext (h x y)
  subst hrel
  rfl

/-- The quotient carrier `R / ρ` of a congruence `ρ`. -/
@[expose] def Quotient (ρ : MNSeminearringCongruence S) : Type u :=
  _root_.Quotient ρ.toSetoid

/-- Canonical projection `R → ρ.Quotient`. -/
@[expose] def mkQuot (ρ : MNSeminearringCongruence S) (x : R) : ρ.Quotient :=
  _root_.Quotient.mk ρ.toSetoid x

theorem mkQuot_eq_iff (ρ : MNSeminearringCongruence S) {x y : R} :
    ρ.mkQuot x = ρ.mkQuot y ↔ ρ.r x y :=
  _root_.Quotient.eq (r := ρ.toSetoid)

/-- Surjectivity of the canonical projection `ρ.mkQuot`. -/
theorem mkQuot_surjective (ρ : MNSeminearringCongruence S) : Function.Surjective ρ.mkQuot :=
  _root_.Quotient.mk_surjective

/-- The induced $m$-ary addition `f'` on `R / ρ`, satisfying
`f'(ρ(x₁), …, ρ(x_m)) = ρ(f(x₁, …, x_m))`. -/
noncomputable def quotAdd (ρ : MNSeminearringCongruence S) (a : Fin m → ρ.Quotient) :
    ρ.Quotient :=
  ρ.mkQuot (S.add (fun i => _root_.Quotient.out (a i)))

/-- The induced $n$-ary multiplication `g'` on `R / ρ`, satisfying
`g'(ρ(y₁), …, ρ(y_n)) = ρ(g(y₁, …, y_n))`. -/
noncomputable def quotMul (ρ : MNSeminearringCongruence S) (b : Fin n → ρ.Quotient) :
    ρ.Quotient :=
  ρ.mkQuot (S.mul (fun j => _root_.Quotient.out (b j)))

/-- Well-definedness / evaluation law for `quotAdd` on congruence classes. -/
theorem quotAdd_mkQuot (ρ : MNSeminearringCongruence S) (x : Fin m → R) :
    ρ.quotAdd (fun i => ρ.mkQuot (x i)) = ρ.mkQuot (S.add x) := by
  dsimp only [quotAdd]
  rw [ρ.mkQuot_eq_iff]
  apply ρ.add_compat
  intro i
  exact (ρ.mkQuot_eq_iff).mp (_root_.Quotient.out_eq (ρ.mkQuot (x i)))

/-- Well-definedness / evaluation law for `quotMul` on congruence classes. -/
theorem quotMul_mkQuot (ρ : MNSeminearringCongruence S) (y : Fin n → R) :
    ρ.quotMul (fun j => ρ.mkQuot (y j)) = ρ.mkQuot (S.mul y) := by
  dsimp only [quotMul]
  rw [ρ.mkQuot_eq_iff]
  apply ρ.mul_compat
  intro j
  exact (ρ.mkQuot_eq_iff).mp (_root_.Quotient.out_eq (ρ.mkQuot (y j)))

/-- The **factor $t$-$(m, n)$-seminearring** `(R / ρ, f', g')` of `S` by a congruence `ρ`. -/
noncomputable def quotient (ρ : MNSeminearringCongruence S) :
    MNSeminearring ρ.Quotient m n t where
  nonempty := let ⟨x₀⟩ := S.nonempty; ⟨ρ.mkQuot x₀⟩
  add := ρ.quotAdd
  mul := ρ.quotMul
  add_assoc := by
    intro q i j
    let a : Fin (m + m - 1) → R := fun r => _root_.Quotient.out (q r)
    have hq : q = fun r => ρ.mkQuot (a r) := by
      funext r
      exact (_root_.Quotient.out_eq (q r)).symm
    rw [hq]
    have hslice : ∀ p : Fin m,
        PolyadicOp.slice (fun r => ρ.mkQuot (a r)) p =
          fun r => ρ.mkQuot (PolyadicOp.slice a p r) :=
      fun _ => rfl
    have hsplice : ∀ (p : Fin m) (v : R),
        PolyadicOp.spliceOuter (fun r => ρ.mkQuot (a r)) p (ρ.mkQuot v) =
          fun r => ρ.mkQuot (PolyadicOp.spliceOuter a p v r) :=
      fun p v => (PolyadicOp.map_spliceOuter ρ.mkQuot a p v).symm
    rw [hslice i, ρ.quotAdd_mkQuot, hsplice i, ρ.quotAdd_mkQuot,
        hslice j, ρ.quotAdd_mkQuot, hsplice j, ρ.quotAdd_mkQuot,
        S.add_assoc a i j]
  mul_assoc := by
    intro q i j
    let a : Fin (n + n - 1) → R := fun r => _root_.Quotient.out (q r)
    have hq : q = fun r => ρ.mkQuot (a r) := by
      funext r
      exact (_root_.Quotient.out_eq (q r)).symm
    rw [hq]
    have hslice : ∀ p : Fin n,
        PolyadicOp.slice (fun r => ρ.mkQuot (a r)) p =
          fun r => ρ.mkQuot (PolyadicOp.slice a p r) :=
      fun _ => rfl
    have hsplice : ∀ (p : Fin n) (v : R),
        PolyadicOp.spliceOuter (fun r => ρ.mkQuot (a r)) p (ρ.mkQuot v) =
          fun r => ρ.mkQuot (PolyadicOp.spliceOuter a p v r) :=
      fun p v => (PolyadicOp.map_spliceOuter ρ.mkQuot a p v).symm
    rw [hslice i, ρ.quotMul_mkQuot, hsplice i, ρ.quotMul_mkQuot,
        hslice j, ρ.quotMul_mkQuot, hsplice j, ρ.quotMul_mkQuot,
        S.mul_assoc a i j]
  mul_distrib := by
    intro qa qb
    let a : Fin m → R := fun k => _root_.Quotient.out (qa k)
    let b : Fin n → R := fun r => _root_.Quotient.out (qb r)
    have hqa : qa = fun k => ρ.mkQuot (a k) := by
      funext k
      exact (_root_.Quotient.out_eq (qa k)).symm
    have hqb : qb = fun r => ρ.mkQuot (b r) := by
      funext r
      exact (_root_.Quotient.out_eq (qb r)).symm
    rw [hqa, hqb, ρ.quotAdd_mkQuot]
    have hrep : ∀ v : R,
        PolyadicOp.replaceAt (fun r => ρ.mkQuot (b r)) t (ρ.mkQuot v) =
          fun r => ρ.mkQuot (PolyadicOp.replaceAt b t v r) :=
      fun v => (PolyadicOp.map_replaceAt ρ.mkQuot b t v).symm
    rw [hrep (S.add a), ρ.quotMul_mkQuot]
    have hR : (fun k => ρ.quotMul
          (PolyadicOp.replaceAt (fun r => ρ.mkQuot (b r)) t (ρ.mkQuot (a k)))) =
        (fun k => ρ.mkQuot (S.mul (PolyadicOp.replaceAt b t (a k)))) := by
      funext k
      rw [hrep (a k), ρ.quotMul_mkQuot]
    rw [hR, ρ.quotAdd_mkQuot, S.mul_distrib a b]

@[simp]
theorem quotient_add_mkQuot (ρ : MNSeminearringCongruence S) (x : Fin m → R) :
    ρ.quotient.add (fun i => ρ.mkQuot (x i)) = ρ.mkQuot (S.add x) :=
  ρ.quotAdd_mkQuot x

@[simp]
theorem quotient_mul_mkQuot (ρ : MNSeminearringCongruence S) (y : Fin n → R) :
    ρ.quotient.mul (fun j => ρ.mkQuot (y j)) = ρ.mkQuot (S.mul y) :=
  ρ.quotMul_mkQuot y

/-- The canonical quotient epimorphism `S → ρ.quotient`. -/
@[expose] noncomputable def mkHom (ρ : MNSeminearringCongruence S) :
    MNSeminearringHom S ρ.quotient where
  toFun := ρ.mkQuot
  map_add' := fun a => (ρ.quotient_add_mkQuot a).symm
  map_mul' := fun b => (ρ.quotient_mul_mkQuot b).symm

@[simp, grind =]
theorem mkHom_apply (ρ : MNSeminearringCongruence S) (x : R) :
    ρ.mkHom x = ρ.mkQuot x :=
  rfl

/-- The canonical projection `ρ.mkHom` is an epimorphism. -/
theorem mkHom_isEpimorphism (ρ : MNSeminearringCongruence S) :
    ρ.mkHom.IsEpimorphism :=
  ρ.mkQuot_surjective

/-- Universal property of the factor seminearring: any homomorphism `ψ : S → S₂` respecting `ρ`
factors uniquely through `ρ.quotient`. -/
@[expose] def lift (ρ : MNSeminearringCongruence S) (ψ : MNSeminearringHom S S₂)
    (h : ∀ {x y : R}, ρ.r x y → ψ x = ψ y) :
    MNSeminearringHom ρ.quotient S₂ where
  toFun := _root_.Quotient.lift ψ (fun _ _ hxy => h hxy)
  map_add' qa := by
    let a : Fin m → R := fun k => _root_.Quotient.out (qa k)
    have hqa : qa = fun k => ρ.mkQuot (a k) := by
      funext k
      exact (_root_.Quotient.out_eq (qa k)).symm
    rw [hqa, ρ.quotient_add_mkQuot]
    exact ψ.map_add a
  map_mul' qb := by
    let b : Fin n → R := fun j => _root_.Quotient.out (qb j)
    have hqb : qb = fun j => ρ.mkQuot (b j) := by
      funext j
      exact (_root_.Quotient.out_eq (qb j)).symm
    rw [hqb, ρ.quotient_mul_mkQuot]
    exact ψ.map_mul b

@[simp, grind =]
theorem lift_mkQuot (ρ : MNSeminearringCongruence S) (ψ : MNSeminearringHom S S₂)
    (h : ∀ {x y : R}, ρ.r x y → ψ x = ψ y) (x : R) :
    ρ.lift ψ h (ρ.mkQuot x) = ψ x :=
  rfl

/-- Uniqueness of the universal factorization `ρ.lift ψ h`: any homomorphism `φ : ρ.quotient → S₂`
satisfying `φ ∘ ρ.mkHom = ψ` equals `ρ.lift ψ h`. -/
theorem lift_unique (ρ : MNSeminearringCongruence S) (ψ : MNSeminearringHom S S₂)
    (h : ∀ {x y : R}, ρ.r x y → ψ x = ψ y) (φ : MNSeminearringHom ρ.quotient S₂)
    (hφ : ∀ x : R, φ (ρ.mkQuot x) = ψ x) :
    φ = ρ.lift ψ h := by
  ext q
  induction q using _root_.Quotient.ind with | _ x =>
  exact hφ x

end MNSeminearringCongruence

namespace MNSeminearringHom

variable {R₁ : Type u} {R₂ : Type v} {m n : ℕ} {t : Fin n}
variable {S₁ : MNSeminearring R₁ m n t} {S₂ : MNSeminearring R₂ m n t}

/-- The **kernel congruence** $\mathrm{Ker}(\psi) = \{(a, b) \in R_1^2 \mid \psi(a) = \psi(b)\}$
of a homomorphism `ψ : S₁ → S₂` is a congruence on `S₁`. -/
@[expose] def kerCongruence (ψ : MNSeminearringHom S₁ S₂) : MNSeminearringCongruence S₁ where
  r := fun a b => ψ a = ψ b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  add_compat := fun hab => by
    rw [ψ.map_add, ψ.map_add]
    congr 1
    funext i
    exact hab i
  mul_compat := fun hcd => by
    rw [ψ.map_mul, ψ.map_mul]
    congr 1
    funext j
    exact hcd j

@[simp]
theorem kerCongruence_r (ψ : MNSeminearringHom S₁ S₂) (a b : R₁) :
    ψ.kerCongruence.r a b ↔ ψ a = ψ b :=
  Iff.rfl

/-- First Isomorphism Theorem for $t$-$(m, n)$-seminearrings: if `ψ : S₁ → S₂` is an epimorphism,
then `R₁ / Ker(ψ)` is isomorphic to `S₂`. -/
noncomputable def quotientKerEquivOfSurjective (ψ : MNSeminearringHom S₁ S₂)
    (hsurj : ψ.IsEpimorphism) :
    MNSeminearringEquiv ψ.kerCongruence.quotient S₂ :=
  MNSeminearringEquiv.ofBijective
    (ψ.kerCongruence.lift ψ (fun h => h))
    ⟨by
      intro q₁ q₂ h
      induction q₁ using _root_.Quotient.ind with | _ x =>
      induction q₂ using _root_.Quotient.ind with | _ y =>
      exact (ψ.kerCongruence.mkQuot_eq_iff).mpr h,
     by
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨ψ.kerCongruence.mkQuot x, rfl⟩⟩

end MNSeminearringHom

end Congruence

end PaperLib
