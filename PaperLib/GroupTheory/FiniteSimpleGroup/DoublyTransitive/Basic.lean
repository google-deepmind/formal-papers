module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Affine and Almost Simple Models of Finite Doubly Transitive Groups and Hering's List

This module develops the (under standard Lean axioms) algebraic and permutation-group models
underlying the Cameron–Praeger classification of finite $2$-transitive permutation groups and
Hering's classification of transitive linear groups over finite prime fields:

1. **Affine semidirect model**: `PaperLib.MulAction.affineSemidirectToAGL`,
   `PaperLib.MulAction.affineSemidirectSubgroup`, `PaperLib.MulAction.affineSemidirectMulEquiv`,
   `PaperLib.MulAction.IsAffineTwoTransitive`, and abelianness of the affine socle.
2. **Almost simple $2$-transitive actions**: `PaperLib.MulAction.IsAlmostSimpleTwoTransitivePair`
   on canonical `Mathlib`/`TauCeti` carriers, degree bound $5 \le n$,
   `PaperLib.MulAction.IsAlmostSimpleTwoTransitive`, and (under standard Lean axioms) mutual
   exclusivity.
3. **Semilinear group and Hering prerequisites**: `PaperLib.LinearEquiv.semilinearOne`
   ($\Gamma\mathrm{L}_1(F / K)$) with exact order $(p^d - 1) d$ on `GaloisField p d`,
   `PaperLib.LinearEquiv.IsHeringInfiniteFamily`, `PaperLib.LinearEquiv.IsHeringSporadic`,
   `PaperLib.LinearEquiv.IsHeringTransitiveLinear`, and
   `PaperLib.MulAction.HasHeringAffineDecomposition`.

## Main definitions

- `PaperLib.MulAction.linearEquivToMulAut`, `PaperLib.MulAction.linearEquivToAffineHom`,
  `PaperLib.MulAction.affineSemidirectToAGL`, `PaperLib.MulAction.affineSemidirectSubgroup`,
  `PaperLib.MulAction.affineSemidirectMulEquiv`, `PaperLib.MulAction.IsAffineTwoTransitive`.
- `PaperLib.ValidLieTypeIndex.pslTwoEight`, `PaperLib.ValidLieTypeIndex.psuThree`,
  `PaperLib.ValidLieTypeIndex.suzukiOfPos`, `PaperLib.ValidLieTypeIndex.reeG2OfPos`,
  `PaperLib.ValidLieTypeIndex.g2Two`, `PaperLib.MulAction.IsAlmostSimpleTwoTransitivePair`,
  `PaperLib.MulAction.IsAlmostSimpleTwoTransitive`.
- `PaperLib.LinearEquiv.semilinearOne`, `PaperLib.LinearEquiv.semilinearOneOfProd`,
  `PaperLib.LinearEquiv.semilinearOneEquivProd`, `PaperLib.LinearEquiv.IsHeringInfiniteFamily`,
  `PaperLib.LinearEquiv.IsHeringSporadic`, `PaperLib.LinearEquiv.IsHeringTransitiveLinear`,
  `PaperLib.MulAction.HasHeringAffineDecomposition`.

## Main results

- `PaperLib.MulAction.mem_affineSemidirectSubgroup_iff_linear_mem`,
  `PaperLib.MulAction.affineSemidirectToAGL_injective`,
  `PaperLib.MulAction.IsAffineTwoTransitive.isMulCommutative_socle`.
- `PaperLib.MulEquiv.isAlmostSimpleTwoTransitivePair_iff`,
  `PaperLib.MulAction.five_le_of_isAlmostSimpleTwoTransitivePair`,
  `PaperLib.MulAction.not_isAlmostSimpleTwoTransitive_of_isAffineTwoTransitive`,
  `PaperLib.MulAction.not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitive`.
- `PaperLib.LinearEquiv.semilinearOne_galoisField_one_eq_top`,
  `PaperLib.LinearEquiv.natCard_semilinearOne_galoisField`.

## References

- P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc.
  **13** (1981), no. 1, 1–22, §5, DOI: `10.1112/blms/13.1.1`.
- P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts, vol. 45,
  Cambridge University Press, Cambridge (1999), §7.3–7.4 and Tables 7.3–7.4 (pp. 193–198),
  ISBN: `978-0-521-65378-7`, DOI: `10.1017/CBO9780511623677`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, vol. 163,
  Springer-Verlag, New York (1996), §7.7 (pp. 235–245, Tables 7.3–7.4),
  ISBN: `978-0-387-94599-6`, DOI: `10.1007/978-1-4612-0731-3`.
- C. Hering, *Transitive linear groups and linear groups which contain irreducible subgroups of
  prime order*, Geom. Dedicata **2** (1974), 425–460, DOI: `10.1007/BF00147570`; II, J. Algebra
  **93** (1985), no. 1, 151–164, DOI: `10.1016/0021-8693(85)90179-6`.
-/

public section

namespace PaperLib

/-! ### Section 1: Affine semidirect model and affine 2-transitive actions -/

namespace MulAction

section SemidirectModel

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- Group homomorphism sending each linear automorphism $e \in V \simeq_l[R] V$ to the induced
group automorphism of `Multiplicative V`. -/
@[expose] def linearEquivToMulAut : (V ≃ₗ[R] V) →* MulAut (Multiplicative V) where
  toFun e := AddEquiv.toMultiplicative e.toAddEquiv
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

/-- Definitional equality unfolding `PaperLib.MulAction.linearEquivToMulAut`. -/
theorem linearEquivToMulAut_def (e : V ≃ₗ[R] V) :
    linearEquivToMulAut R V e = AddEquiv.toMultiplicative e.toAddEquiv := rfl

/-- Group homomorphism embedding linear automorphisms $V \simeq_l[R] V$ into the affine general
linear group $V \simeq_a[R] V$ as origin-fixing affine automorphisms. -/
@[expose] def linearEquivToAffineHom : (V ≃ₗ[R] V) →* (V ≃ᵃ[R] V) where
  toFun e := e.toAffineEquiv
  map_one' := AffineEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AffineEquiv.ext fun _ ↦ rfl

/-- Definitional equality unfolding `PaperLib.MulAction.linearEquivToAffineHom`. -/
theorem linearEquivToAffineHom_def (e : V ≃ₗ[R] V) :
    linearEquivToAffineHom R V e = e.toAffineEquiv := rfl

section BaseSimp

variable {R V}

/-- Action of `linearEquivToMulAut` on `Multiplicative V` after converting back to `V`. -/
@[simp, grind =]
theorem toAdd_linearEquivToMulAut_apply (e : V ≃ₗ[R] V) (v : Multiplicative V) :
    (linearEquivToMulAut R V e v).toAdd = e v.toAdd := rfl

/-- Pointwise action of `linearEquivToAffineHom R V e` on `x : V`. -/
@[simp, grind =]
theorem linearEquivToAffineHom_apply (e : V ≃ₗ[R] V) (x : V) :
    linearEquivToAffineHom R V e x = e x := rfl

end BaseSimp

/-- Canonical semidirect product homomorphism $(V \rtimes G_0) \to^* (V \simeq_a[R] V)$ sending
$(v, g_0)$ to $x \mapsto v + g_0(x)$ inside $\mathrm{AGL}(V)$ for $G_0 \le (V \simeq_l[R] V)$. -/
@[expose] def affineSemidirectToAGL (G₀ : Subgroup (V ≃ₗ[R] V)) :
    Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀ →* (V ≃ᵃ[R] V) where
  toFun p := AffineEquiv.constVAdd R V p.left.toAdd * linearEquivToAffineHom R V p.right.val
  map_one' := AffineEquiv.ext fun x ↦ by
    simp only [SemidirectProduct.one_left, toAdd_one, AffineEquiv.constVAdd_zero,
      SemidirectProduct.one_right, Subgroup.coe_one, map_one, mul_one]; rfl
  map_mul' p₁ p₂ := AffineEquiv.ext fun x ↦ by
    simp only [SemidirectProduct.mul_left, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype, toAdd_mul, toAdd_linearEquivToMulAut_apply,
      SemidirectProduct.mul_right, Subgroup.coe_mul, map_mul, AffineEquiv.coe_mul,
      AffineEquiv.constVAdd_apply, linearEquivToAffineHom_apply, vadd_eq_add, map_add, add_assoc]

/-- Definitional equality unfolding `PaperLib.MulAction.affineSemidirectToAGL`. -/
theorem affineSemidirectToAGL_def (G₀ : Subgroup (V ≃ₗ[R] V))
    (p : Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀) :
    affineSemidirectToAGL R V G₀ p =
      AffineEquiv.constVAdd R V p.left.toAdd * linearEquivToAffineHom R V p.right.val := rfl

/-- The affine semidirect subgroup $V \rtimes G_0 \le (V \simeq_a[R] V)$ inside $\mathrm{AGL}(V)$
generated by all translations and a linear stabilizer $G_0 \le \mathrm{GL}(V)$. -/
@[expose] def affineSemidirectSubgroup (G₀ : Subgroup (V ≃ₗ[R] V)) : Subgroup (V ≃ᵃ[R] V) :=
  (affineSemidirectToAGL R V G₀).range

/-- Definitional equality unfolding `PaperLib.MulAction.affineSemidirectSubgroup`. -/
theorem affineSemidirectSubgroup_def (G₀ : Subgroup (V ≃ₗ[R] V)) :
    affineSemidirectSubgroup R V G₀ = (affineSemidirectToAGL R V G₀).range := rfl

section SimpAPI

variable {R V}

/-- Pointwise evaluation formula for `affineSemidirectToAGL`. -/
@[simp, grind =]
theorem affineSemidirectToAGL_apply (G₀ : Subgroup (V ≃ₗ[R] V))
    (p : Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀) (x : V) :
    affineSemidirectToAGL R V G₀ p x = p.left.toAdd + (p.right : V ≃ₗ[R] V) x := rfl

/-- Linear part of `affineSemidirectToAGL R V G₀ p`. -/
@[simp, grind =]
theorem affineSemidirectToAGL_linear (G₀ : Subgroup (V ≃ₗ[R] V))
    (p : Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀) :
    (affineSemidirectToAGL R V G₀ p).linear = (p.right : V ≃ₗ[R] V) := by
  ext x
  have h := (affineSemidirectToAGL R V G₀ p).map_vadd 0 x
  simp only [vadd_eq_add, add_zero, affineSemidirectToAGL_apply, map_zero] at h
  rw [add_comm] at h; exact (add_right_cancel h).symm

/-- Membership characterization for `PaperLib.MulAction.affineSemidirectSubgroup`. -/
@[grind =]
theorem mem_affineSemidirectSubgroup_iff {G₀ : Subgroup (V ≃ₗ[R] V)} {f : V ≃ᵃ[R] V} :
    f ∈ affineSemidirectSubgroup R V G₀ ↔
      ∃ p : Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀,
        affineSemidirectToAGL R V G₀ p = f := Iff.rfl

/-- An affine automorphism belongs to `affineSemidirectSubgroup R V G₀` iff its linear part lies
in `G₀`. -/
theorem mem_affineSemidirectSubgroup_iff_linear_mem {G₀ : Subgroup (V ≃ₗ[R] V)} {f : V ≃ᵃ[R] V} :
    f ∈ affineSemidirectSubgroup R V G₀ ↔ f.linear ∈ G₀ := by
  refine ⟨fun ⟨p, hp⟩ ↦ by rw [← hp, affineSemidirectToAGL_linear]; exact p.right.property, fun hf
      ↦ ?_⟩
  refine ⟨⟨Multiplicative.ofAdd (f 0), ⟨f.linear, hf⟩⟩, AffineEquiv.ext fun x ↦ ?_⟩
  simpa only [vadd_eq_add, add_zero, affineSemidirectToAGL_apply, toAdd_ofAdd, add_comm] using
    (f.map_vadd 0 x).symm

end SimpAPI

/-- `PaperLib.MulAction.affineSemidirectToAGL` is injective:
$(v, g_0) \mapsto (x \mapsto v + g_0(x))$ embeds $V \rtimes G_0$ faithfully into $V \simeq_a[R] V$.
-/
theorem affineSemidirectToAGL_injective (G₀ : Subgroup (V ≃ₗ[R] V)) :
    Function.Injective (affineSemidirectToAGL R V G₀) := by
  intro p₁ p₂ h
  have h0 : p₁.left.toAdd = p₂.left.toAdd := by
    simpa only [affineSemidirectToAGL_apply, map_zero, add_zero] using DFunLike.congr_fun h 0
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective h0) ?_
  ext x; simpa only [affineSemidirectToAGL_apply, h0, add_right_inj] using DFunLike.congr_fun h x

/-- Canonical computable group isomorphism between $V \rtimes G_0$ and its subgroup image
`PaperLib.MulAction.affineSemidirectSubgroup` inside $V \simeq_a[R] V$. -/
@[expose] def affineSemidirectMulEquiv (G₀ : Subgroup (V ≃ₗ[R] V)) :
    (Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀) ≃*
      affineSemidirectSubgroup R V G₀ where
  toFun p := ⟨affineSemidirectToAGL R V G₀ p, ⟨p, rfl⟩⟩
  invFun f :=
    ⟨Multiplicative.ofAdd
        (f.val 0), ⟨f.val.linear, mem_affineSemidirectSubgroup_iff_linear_mem.mp f.property⟩⟩
  left_inv p := SemidirectProduct.ext
    (Multiplicative.toAdd.injective <| by
      simp only [toAdd_ofAdd, affineSemidirectToAGL_apply, map_zero, add_zero])
    (Subtype.ext (affineSemidirectToAGL_linear G₀ p))
  right_inv f := Subtype.ext <| AffineEquiv.ext fun x ↦ by
    simpa only [vadd_eq_add, add_zero, affineSemidirectToAGL_apply, toAdd_ofAdd, add_comm] using
      (f.val.map_vadd 0 x).symm
  map_mul' p₁ p₂ := Subtype.ext (map_mul (affineSemidirectToAGL R V G₀) p₁ p₂)

section EquivSimp

variable {R V}

/-- Forward coercion formula for `affineSemidirectMulEquiv`. -/
@[simp, grind =]
theorem coe_affineSemidirectMulEquiv_apply (G₀ : Subgroup (V ≃ₗ[R] V))
    (p : Multiplicative V ⋊[(linearEquivToMulAut R V).comp G₀.subtype] G₀) :
    (affineSemidirectMulEquiv R V G₀ p : V ≃ᵃ[R] V) = affineSemidirectToAGL R V G₀ p := rfl

/-- Translation component of `(affineSemidirectMulEquiv R V G₀).symm f`. -/
@[simp, grind =]
theorem affineSemidirectMulEquiv_symm_left (G₀ : Subgroup (V ≃ₗ[R] V))
    (f : affineSemidirectSubgroup R V G₀) :
    ((affineSemidirectMulEquiv R V G₀).symm f).left = Multiplicative.ofAdd (f.val 0) := rfl

/-- Linear component of `(affineSemidirectMulEquiv R V G₀).symm f`. -/
@[simp, grind =]
theorem coe_affineSemidirectMulEquiv_symm_right (G₀ : Subgroup (V ≃ₗ[R] V))
    (f : affineSemidirectSubgroup R V G₀) :
    (((affineSemidirectMulEquiv R V G₀).symm f).right : V ≃ₗ[R] V) = f.val.linear := rfl

end EquivSimp

end SemidirectModel

/-- A group action of $G$ on $\Omega$ is an **affine $2$-transitive action** if there exist a prime
$p$, $d \ge 1$, and a linear stabilizer $G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$ acting transitively
on $\mathbb{F}_p^d \setminus \{0\}$ such that $|\Omega| = p^d$, the socle
$\mathrm{Soc}(G) \simeq^* \mathbb{F}_p^d$ acts regularly on $\Omega$, and $(G, \Omega)$ is
permutation-isomorphic to $\mathbb{F}_p^d \rtimes G_0 \le \mathrm{AGL}_d(\mathbb{F}_p)$ sending
$\mathrm{Soc}(G)$ onto the translation subgroup. -/
@[expose] def IsAffineTwoTransitive (G Ω : Type*) [Group G] [_root_.MulAction G Ω] : Prop :=
  ∃ (p d : ℕ) (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),
    p.Prime ∧ 1 ≤ d ∧ Nat.card Ω = p ^ d ∧
    _root_.MulAction.IsPretransitive (Subgroup.socle G) Ω ∧
    (∀ ω : Ω, _root_.MulAction.stabilizer (Subgroup.socle G) ω = ⊥) ∧
    Nonempty (Subgroup.socle G ≃* Multiplicative (Fin d → ZMod p)) ∧
    (∀ u w : Fin d → ZMod p, u ≠ 0 → w ≠ 0 →
      ∃ g₀ : G₀, (g₀ : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) u = w) ∧
    ∃ (φ : G ≃* affineSemidirectSubgroup (ZMod p) (Fin d → ZMod p) G₀)
      (e : Ω ≃ (Fin d → ZMod p)),
      (∀ (g : G) (ω : Ω),
        e (g • ω) = (φ g : (Fin d → ZMod p) ≃ᵃ[ZMod p] (Fin d → ZMod p)) (e ω)) ∧
      (Subgroup.socle G).map φ.toMonoidHom =
        (AffineEquiv.constVAddHom (ZMod p) (Fin d → ZMod p)).range.subgroupOf
          (affineSemidirectSubgroup (ZMod p) (Fin d → ZMod p) G₀)

/-- Characterization unfolding `PaperLib.MulAction.IsAffineTwoTransitive`. -/
@[grind =]
theorem isAffineTwoTransitive_iff (G Ω : Type*) [Group G] [_root_.MulAction G Ω] :
    IsAffineTwoTransitive G Ω ↔
      ∃ (p d : ℕ) (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),
        p.Prime ∧ 1 ≤ d ∧ Nat.card Ω = p ^ d ∧
        _root_.MulAction.IsPretransitive (Subgroup.socle G) Ω ∧
        (∀ ω : Ω, _root_.MulAction.stabilizer (Subgroup.socle G) ω = ⊥) ∧
        Nonempty (Subgroup.socle G ≃* Multiplicative (Fin d → ZMod p)) ∧
        (∀ u w : Fin d → ZMod p, u ≠ 0 → w ≠ 0 →
          ∃ g₀ : G₀, (g₀ : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) u = w) ∧
        ∃ (φ : G ≃* affineSemidirectSubgroup (ZMod p) (Fin d → ZMod p) G₀)
          (e : Ω ≃ (Fin d → ZMod p)),
          (∀ (g : G) (ω : Ω),
            e (g • ω) = (φ g : (Fin d → ZMod p) ≃ᵃ[ZMod p] (Fin d → ZMod p)) (e ω)) ∧
          (Subgroup.socle G).map φ.toMonoidHom =
            (AffineEquiv.constVAddHom (ZMod p) (Fin d → ZMod p)).range.subgroupOf
              (affineSemidirectSubgroup (ZMod p) (Fin d → ZMod p) G₀) := Iff.rfl

/-- In any affine $2$-transitive action, the socle $\mathrm{Soc}(G) \simeq^* \mathbb{F}_p^d$ is
commutative. -/
theorem IsAffineTwoTransitive.isMulCommutative_socle {G Ω : Type*} [Group G]
    [_root_.MulAction G Ω] (h : IsAffineTwoTransitive G Ω) :
    IsMulCommutative (Subgroup.socle G) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨e⟩, _, _⟩ := h
  exact .of_comm fun a b ↦ e.injective (by simp only [map_mul, mul_comm])

end MulAction

/-! ### Section 2: Almost simple 2-transitive pairs and mutual exclusivity -/

namespace ValidLieTypeIndex

open TauCeti (LieTypeIndex PrimePower)

/-- Canonical `TauCeti.ValidLieTypeIndex` for $\mathrm{PSL}_2(8) = A_1(8) \cong {}^2 G_2(3)'$. -/
@[expose] def pslTwoEight : TauCeti.ValidLieTypeIndex :=
  ⟨LieTypeIndex.A 1 ⟨2, 3, Nat.prime_two, by decide⟩,
    (LieTypeIndex.valid_iff _).mpr ⟨(LieTypeIndex.inStandardRange_iff _).mpr ⟨le_rfl,
      fun _ ↦ by simp⟩, fun h ↦ by rw [LieTypeIndex.isDuplicateRepresentative_iff] at h; simp at h⟩⟩

/-- Underlying `LieTypeIndex` of `PaperLib.ValidLieTypeIndex.pslTwoEight`. -/
@[simp, grind =]
theorem pslTwoEight_val : pslTwoEight.val = LieTypeIndex.A 1 ⟨2, 3, Nat.prime_two, by decide⟩ := rfl

/-- Canonical `TauCeti.ValidLieTypeIndex` for $\mathrm{PSU}_3(q) = {}^2 A_2(q)$ ($q \ge 3$). -/
@[expose] def psuThree (q : PrimePower) (hq : 3 ≤ q.card) : TauCeti.ValidLieTypeIndex :=
  ⟨LieTypeIndex.twistedA 2 q, (LieTypeIndex.valid_iff _).mpr
    ⟨(LieTypeIndex.inStandardRange_iff _).mpr ⟨le_rfl, fun _ ↦ hq⟩,
      fun h ↦ (LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- Underlying `LieTypeIndex` of `PaperLib.ValidLieTypeIndex.psuThree`. -/
@[simp, grind =]
theorem psuThree_val (q : PrimePower) (hq : 3 ≤ q.card) :
    (psuThree q hq).val = LieTypeIndex.twistedA 2 q := rfl

/-- Canonical `TauCeti.ValidLieTypeIndex` for $\mathrm{Sz}(2^{2m+1}) = {}^2 B_2(2^{2m+1})$
($m \ge 1$). -/
@[expose] def suzukiOfPos (m : ℕ) (hm : 1 ≤ m) : TauCeti.ValidLieTypeIndex :=
  ⟨LieTypeIndex.suzuki m, (LieTypeIndex.valid_iff _).mpr
    ⟨(LieTypeIndex.inStandardRange_iff _).mpr hm,
      fun h ↦ (LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- Underlying `LieTypeIndex` of `PaperLib.ValidLieTypeIndex.suzukiOfPos`. -/
@[simp, grind =]
theorem suzukiOfPos_val (m : ℕ) (hm : 1 ≤ m) : (suzukiOfPos m hm).val = LieTypeIndex.suzuki m := rfl

/-- Canonical `TauCeti.ValidLieTypeIndex` for the small Ree group ${}^2 G_2(3^{2m+1})$
($m \ge 1$). -/
@[expose] def reeG2OfPos (m : ℕ) (hm : 1 ≤ m) : TauCeti.ValidLieTypeIndex :=
  ⟨LieTypeIndex.reeG2 m, (LieTypeIndex.valid_iff _).mpr
    ⟨(LieTypeIndex.inStandardRange_iff _).mpr hm,
      fun h ↦ (LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- Underlying `LieTypeIndex` of `PaperLib.ValidLieTypeIndex.reeG2OfPos`. -/
@[simp, grind =]
theorem reeG2OfPos_val (m : ℕ) (hm : 1 ≤ m) : (reeG2OfPos m hm).val = LieTypeIndex.reeG2 m := rfl

/-- Canonical `TauCeti.ValidLieTypeIndex` for $G_2(2^f)$ ($f \ge 2$). -/
@[expose] def g2Two (f : ℕ) (hf : 2 ≤ f) : TauCeti.ValidLieTypeIndex :=
  ⟨LieTypeIndex.G2 ⟨2, f, Nat.prime_two, by omega⟩, (LieTypeIndex.valid_iff _).mpr
    ⟨(LieTypeIndex.inStandardRange_iff _).mpr <| by
        dsimp only; rw [PrimePower.card_def]; dsimp only
        have : 2 ^ 2 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf; omega,
      fun h ↦ (LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- Underlying `LieTypeIndex` of `PaperLib.ValidLieTypeIndex.g2Two`. -/
@[simp, grind =]
theorem g2Two_val (f : ℕ) (hf : 2 ≤ f) :
    (g2Two f hf).val = LieTypeIndex.G2 ⟨2, f, Nat.prime_two, by omega⟩ := rfl

end ValidLieTypeIndex

namespace MulAction

/-- Exhaustive Cameron–Praeger list of nonabelian simple socle–degree pairs $(S, n)$ occurring in
finite almost simple $2$-transitive permutation groups: alternating $(A_n, n)$ ($n \ge 5$) and
$(A_7, 15)$; projective linear $(\mathrm{PSL}_m(q), (q^m - 1)/(q - 1))$ ($m \ge 2$,
$(m, q) \notin \{(2, 2), (2, 3)\}$), $(\mathrm{PSL}_2(11), 11)$, and $(\mathrm{PSL}_2(8), 28)$;
symplectic $(\mathrm{Sp}_{2m}(2), 2^{m-1}(2^m \pm 1))$ ($m \ge 3$); unitary
$(\mathrm{PSU}_3(q), q^3 + 1)$ ($q \ge 3$); Suzuki $(\mathrm{Sz}(2^{2m+1}), (2^{2m+1})^2 + 1)$
($m \ge 1$); Ree $({}^2 G_2(3^{2m+1}), (3^{2m+1})^3 + 1)$ ($m \ge 1$); and the eight sporadic pairs
$(M_{11}, 11)$, $(M_{11}, 12)$, $(M_{12}, 12)$, $(M_{22}, 22)$, $(M_{23}, 23)$, $(M_{24}, 24)$,
$(\mathrm{HS}, 176)$, $(\mathrm{Co}_3, 276)$. -/
@[expose] def IsAlmostSimpleTwoTransitivePair (S : Type*) [Group S] (n : ℕ) : Prop :=
  (5 ≤ n ∧ Nonempty (S ≃* alternatingGroup (Fin n))) ∨
  (n = 15 ∧ Nonempty (S ≃* alternatingGroup (Fin 7))) ∨
  (∃ (m : ℕ) (q : TauCeti.PrimePower), 2 ≤ m ∧ (m = 2 → 4 ≤ q.card) ∧
    n = (q.card ^ m - 1) / (q.card - 1) ∧
    (have : Fact q.p.Prime := ⟨q.prime_p⟩
     Nonempty (S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin m) (GaloisField q.p q.exponent)))) ∨
  (n = 11 ∧ Nonempty (S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))) ∨
  (n = 28 ∧ Nonempty (S ≃* PaperLib.ValidLieTypeIndex.pslTwoEight.Group)) ∨
  (∃ m : ℕ, 3 ≤ m ∧ (n = 2 ^ (m - 1) * (2 ^ m + 1) ∨ n = 2 ^ (m - 1) * (2 ^ m - 1)) ∧
    Nonempty (S ≃* Matrix.symplecticGroup (Fin m) (ZMod 2))) ∨
  (∃ (q : TauCeti.PrimePower) (hq : 3 ≤ q.card), n = q.card ^ 3 + 1 ∧
    Nonempty (S ≃* (PaperLib.ValidLieTypeIndex.psuThree q hq).Group)) ∨
  (∃ (m : ℕ) (hm : 1 ≤ m), n = (2 ^ (2 * m + 1)) ^ 2 + 1 ∧
    Nonempty (S ≃* (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm).Group)) ∨
  (∃ (m : ℕ) (hm : 1 ≤ m), n = (3 ^ (2 * m + 1)) ^ 3 + 1 ∧
    Nonempty (S ≃* (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm).Group)) ∨
  (∃ s : TauCeti.SporadicName,
    ((s = .M11 ∧ (n = 11 ∨ n = 12)) ∨ (s = .M12 ∧ n = 12) ∨ (s = .M22 ∧ n = 22) ∨
      (s = .M23 ∧ n = 23) ∨ (s = .M24 ∧ n = 24) ∨ (s = .HS ∧ n = 176) ∨ (s = .Co3 ∧ n = 276)) ∧
    Nonempty (S ≃* s.Group))

private theorem isAlmostSimpleTwoTransitivePair_of_mulEquiv {S₁ S₂ : Type*} [Group S₁] [Group S₂]
    {n : ℕ} (e : S₁ ≃* S₂) (h : IsAlmostSimpleTwoTransitivePair S₁ n) :
    IsAlmostSimpleTwoTransitivePair S₂ n := by
  have tr : ∀ {T : Type} [Group T], Nonempty (S₁ ≃* T) → Nonempty (S₂ ≃* T) :=
    fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩
  rcases h with ⟨h5, hf⟩ | ⟨rfl, hf⟩ | ⟨m, q, hm, hmq, rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ |
    ⟨m, hm, hn, hf⟩ | ⟨q, hq, rfl, hf⟩ | ⟨m, hm, rfl, hf⟩ | ⟨m, hm, rfl, hf⟩ | ⟨s, hs, hf⟩
  · exact .inl ⟨h5, tr hf⟩
  · exact .inr (.inl ⟨rfl, tr hf⟩)
  · exact .inr (.inr (.inl ⟨m, q, hm, hmq, rfl,
      by have : Fact q.p.Prime := ⟨q.prime_p⟩; exact tr hf⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, tr hf⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, tr hf⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨m, hm, hn, tr hf⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨q, hq, rfl, tr hf⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, hm, rfl, tr hf⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, hm, rfl, tr hf⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, hs, tr hf⟩))))))))

end MulAction

namespace MulEquiv

/-- Group isomorphisms preserve `PaperLib.MulAction.IsAlmostSimpleTwoTransitivePair`. -/
theorem isAlmostSimpleTwoTransitivePair_iff {S₁ S₂ : Type*} [Group S₁] [Group S₂]
    (e : S₁ ≃* S₂) (n : ℕ) :
    PaperLib.MulAction.IsAlmostSimpleTwoTransitivePair S₁ n ↔
      PaperLib.MulAction.IsAlmostSimpleTwoTransitivePair S₂ n :=
  ⟨PaperLib.MulAction.isAlmostSimpleTwoTransitivePair_of_mulEquiv e,
    PaperLib.MulAction.isAlmostSimpleTwoTransitivePair_of_mulEquiv e.symm⟩

end MulEquiv

namespace MulAction

/-- Every almost simple $2$-transitive socle–degree pair $(S, n)$ has degree $n \ge 5$. -/
theorem five_le_of_isAlmostSimpleTwoTransitivePair {S : Type*} [Group S] {n : ℕ}
    (h : IsAlmostSimpleTwoTransitivePair S n) : 5 ≤ n := by
  rcases h with ⟨h5, _⟩ | ⟨rfl, _⟩ | ⟨m, q, hm, hmq, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨m, hm, hn, _⟩ | ⟨q, hq, rfl, _⟩ | ⟨m, hm, rfl, _⟩ | ⟨m, hm, rfl, _⟩ | ⟨_, hs, _⟩
  · exact h5
  · omega
  · have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
    rw [Nat.le_div_iff_mul_le (by omega : 0 < q.card - 1)]
    rcases eq_or_lt_of_le hm with rfl | hm3
    · have hq4 : 4 ≤ q.card := hmq rfl
      have hsq : (q.card - 1) * (q.card + 1) = q.card ^ 2 - 1 := by
        simpa only [one_pow, mul_comm] using (Nat.sq_sub_sq q.card 1).symm
      have : 5 * (q.card - 1) ≤ (q.card - 1) * (q.card + 1) :=
        mul_comm 5 _ ▸ Nat.mul_le_mul_left _ (by omega)
      omega
    · have hpow : q.card ^ 3 ≤ q.card ^ m := Nat.pow_le_pow_right (by omega) hm3
      obtain ⟨k, hk⟩ : ∃ k, q.card = k + 2 := ⟨q.card - 2, by omega⟩
      have : 5 * (k + 1) + 1 ≤ (k + 2) ^ 3 := by
        have : (k + 2) ^ 3 = (k + 2) * (k + 2) * (k + 2) := by ring
        nlinarith
      rw [hk] at hpow ⊢; omega
  · omega
  · omega
  · have h1 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    rcases hn with rfl | rfl
    · have := Nat.mul_le_mul h1 (by omega : 9 ≤ 2 ^ m + 1); omega
    · have := Nat.mul_le_mul h1 (by omega : 7 ≤ 2 ^ m - 1); omega
  · have := Nat.pow_le_pow_left hq 3; omega
  · have h8 : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.pow_le_pow_left h8 2; omega
  · have h27 : 3 ^ 3 ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.pow_le_pow_left h27 3; omega
  · rcases hs with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ <;> omega

/-- A group action of $G$ on $\Omega$ is an **almost simple $2$-transitive action** if $\Omega$ is
finite, $G$ acts faithfully and $2$-pretransitively on $\Omega$, $G$ is almost simple, the pair
$(\mathrm{Soc}(G), |\Omega|)$ lies in `PaperLib.MulAction.IsAlmostSimpleTwoTransitivePair`, and at
the exceptional parameter $(\mathrm{PSL}_2(8), 28)$ one has
$G \simeq^* \mathrm{Aut}(\mathrm{Soc}(G))$. -/
@[expose] def IsAlmostSimpleTwoTransitive (G Ω : Type*) [Group G] [_root_.MulAction G Ω] : Prop :=
  Finite Ω ∧ FaithfulSMul G Ω ∧ _root_.MulAction.IsMultiplyPretransitive G Ω 2 ∧
    Group.IsAlmostSimple G ∧
    IsAlmostSimpleTwoTransitivePair (Subgroup.socle G) (Nat.card Ω) ∧
    (Nat.card Ω = 28 →
      Nonempty (Subgroup.socle G ≃* PaperLib.ValidLieTypeIndex.pslTwoEight.Group) →
      Nonempty (G ≃* MulAut (Subgroup.socle G)))

/-- Characterization unfolding `PaperLib.MulAction.IsAlmostSimpleTwoTransitive`. -/
@[grind =]
theorem isAlmostSimpleTwoTransitive_iff (G Ω : Type*) [Group G] [_root_.MulAction G Ω] :
    IsAlmostSimpleTwoTransitive G Ω ↔
      Finite Ω ∧ FaithfulSMul G Ω ∧ _root_.MulAction.IsMultiplyPretransitive G Ω 2 ∧
        Group.IsAlmostSimple G ∧
        IsAlmostSimpleTwoTransitivePair (Subgroup.socle G) (Nat.card Ω) ∧
        (Nat.card Ω = 28 →
          Nonempty (Subgroup.socle G ≃* PaperLib.ValidLieTypeIndex.pslTwoEight.Group) →
          Nonempty (G ≃* MulAut (Subgroup.socle G))) := Iff.rfl

/-- **Under standard Lean axioms, mutual exclusivity**: no group action $(G, \Omega)$ can be both
affine $2$-transitive and almost simple $2$-transitive, because $\mathrm{Soc}(G)$ is abelian in the
affine case and nonabelian simple in the almost simple case. -/
theorem not_isAlmostSimpleTwoTransitive_of_isAffineTwoTransitive {G Ω : Type*} [Group G]
    [_root_.MulAction G Ω] (hAff : IsAffineTwoTransitive G Ω) :
    ¬ IsAlmostSimpleTwoTransitive G Ω :=
  fun hAS ↦ (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
    hAS.2.2.2.1).isNonabelianSimple.not_isMulCommutative hAff.isMulCommutative_socle

/-- Symmetric (under standard Lean axioms) mutual exclusivity: an almost simple $2$-transitive
action is never affine $2$-transitive. -/
theorem not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitive {G Ω : Type*} [Group G]
    [_root_.MulAction G Ω] (hAS : IsAlmostSimpleTwoTransitive G Ω) :
    ¬ IsAffineTwoTransitive G Ω :=
  fun hAff ↦ not_isAlmostSimpleTwoTransitive_of_isAffineTwoTransitive hAff hAS

end MulAction

/-! ### Section 3: One-dimensional semilinear group and Hering's classification -/

namespace LinearEquiv

section SemilinearOne

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- The one-dimensional semilinear group $\Gamma\mathrm{L}_1(F / K) \le (F \simeq_l[K] F)$,
consisting of all $K$-linear bijections of $F$ of the form $x \mapsto a \cdot \sigma(x)$ with
$a \in F^\times$ and $\sigma \in \mathrm{Aut}_K(F)$. -/
@[expose] def semilinearOne : Subgroup (F ≃ₗ[K] F) where
  carrier := {f | ∃ (a : Fˣ) (σ : F ≃ₐ[K] F), ∀ x : F, f x = (a : F) * σ x}
  one_mem' := ⟨1, AlgEquiv.refl, fun x ↦ by simp⟩
  mul_mem' {f₁ f₂} := by
    rintro ⟨a₁, σ₁, h₁⟩ ⟨a₂, σ₂, h₂⟩
    have hne : σ₁ (a₂ : F) ≠ 0 := fun h ↦ a₂.ne_zero (σ₁.injective (h.trans (map_zero σ₁).symm))
    refine ⟨a₁ * Units.mk0 (σ₁ (a₂ : F)) hne, σ₂.trans σ₁, fun x ↦ ?_⟩
    change f₁ (f₂ x) = _
    rw [h₁, h₂, map_mul, Units.val_mul, Units.val_mk0, AlgEquiv.trans_apply, mul_assoc]
  inv_mem' {f} := by
    rintro ⟨a, σ, hf⟩
    have hne : σ.symm (a⁻¹ : Fˣ) ≠ 0 :=
      fun h ↦ a⁻¹.ne_zero (σ.symm.injective (h.trans (map_zero σ.symm).symm))
    refine ⟨Units.mk0 (σ.symm (a⁻¹ : Fˣ)) hne, σ.symm, fun x ↦ ?_⟩
    have hinv : f (σ.symm ((a⁻¹ : Fˣ) * x)) = x := by
      rw [hf, AlgEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
    have h := congrArg f.symm hinv
    rw [_root_.LinearEquiv.symm_apply_apply] at h
    change f.symm x = _; rw [← h, map_mul, Units.val_mk0]

/-- Definitional carrier equality for `PaperLib.LinearEquiv.semilinearOne`. -/
theorem semilinearOne_def :
    (semilinearOne K F : Set (F ≃ₗ[K] F)) =
      {f | ∃ (a : Fˣ) (σ : F ≃ₐ[K] F), ∀ x : F, f x = (a : F) * σ x} := rfl

/-- Constructor mapping $(a, \sigma) \in F^\times \times \mathrm{Aut}_K(F)$ to the semilinear
automorphism $x \mapsto a \cdot \sigma(x)$ in `PaperLib.LinearEquiv.semilinearOne K F`. -/
@[expose] def semilinearOneOfProd (p : Fˣ × (F ≃ₐ[K] F)) : semilinearOne K F :=
  ⟨{ toFun := fun x ↦ (p.1 : F) * p.2 x
     map_add' := fun x y ↦ by rw [map_add, mul_add]
     map_smul' := fun c x ↦ by
       simp only [RingHom.id_apply, Algebra.smul_def]
       rw [map_mul, AlgEquiv.commutes, mul_left_comm]
     invFun := fun y ↦ p.2.symm ((p.1⁻¹ : Fˣ) * y)
     left_inv := fun x ↦ by
       dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul, AlgEquiv.symm_apply_apply]
     right_inv := fun y ↦ by
       dsimp only; rw [AlgEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul] },
    ⟨p.1, p.2, fun _ ↦ rfl⟩⟩

/-- Explicit bijection $F^\times \times \mathrm{Aut}_K(F) \simeq \Gamma\mathrm{L}_1(F / K)$ sending
$(a, \sigma)$ to the $K$-linear automorphism $x \mapsto a \cdot \sigma(x)$. -/
@[expose] noncomputable def semilinearOneEquivProd : Fˣ × (F ≃ₐ[K] F) ≃ semilinearOne K F :=
  Equiv.ofBijective (semilinearOneOfProd K F)
    ⟨fun ⟨a₁, σ₁⟩ ⟨a₂, σ₂⟩ h ↦ by
        have hfun : ∀ x : F, (a₁ : F) * σ₁ x = (a₂ : F) * σ₂ x :=
          fun x ↦ DFunLike.congr_fun (congrArg Subtype.val h) x
        have ha : a₁ = a₂ := Units.ext <| by simpa only [map_one, mul_one] using hfun 1
        subst ha
        exact Prod.ext rfl (AlgEquiv.ext fun x ↦ mul_left_cancel₀ a₁.ne_zero (hfun x)),
      fun ⟨f, a, σ, hf⟩ ↦ ⟨⟨a, σ⟩, Subtype.ext (_root_.LinearEquiv.ext fun x ↦ (hf x).symm)⟩⟩

section SimpAPI

variable {K F}

/-- Membership characterization for `PaperLib.LinearEquiv.semilinearOne`. -/
@[grind =]
theorem mem_semilinearOne_iff {f : F ≃ₗ[K] F} :
    f ∈ semilinearOne K F ↔ ∃ (a : Fˣ) (σ : F ≃ₐ[K] F), ∀ x : F, f x = (a : F) * σ x := Iff.rfl

/-- Pointwise evaluation formula for `PaperLib.LinearEquiv.semilinearOneOfProd`. -/
@[simp, grind =]
theorem coe_semilinearOneOfProd_apply (a : Fˣ) (σ : F ≃ₐ[K] F) (x : F) :
    ((semilinearOneOfProd K F (a, σ) : F ≃ₗ[K] F) x) = (a : F) * σ x := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearEquiv.semilinearOneEquivProd`. -/
@[simp, grind =]
theorem coe_semilinearOneEquivProd_apply (a : Fˣ) (σ : F ≃ₐ[K] F) (x : F) :
    ((semilinearOneEquivProd K F (a, σ) : F ≃ₗ[K] F) x) = (a : F) * σ x := rfl

end SimpAPI

end SemilinearOne

/-- Over the prime field $\mathbb{F}_p$, we have
$\Gamma\mathrm{L}_1(\mathbb{F}_p) = \mathrm{GL}_1(\mathbb{F}_p)$. -/
theorem semilinearOne_galoisField_one_eq_top (p : ℕ) [Fact p.Prime] :
    semilinearOne (ZMod p) (GaloisField p 1) = ⊤ := by
  rw [eq_top_iff]; intro f _; rw [mem_semilinearOne_iff]
  have h1 : f 1 ≠ 0 := fun h0 ↦ one_ne_zero (f.injective (h0.trans (map_zero f).symm))
  refine ⟨Units.mk0 (f 1) h1, AlgEquiv.refl, fun x ↦ ?_⟩
  let e : GaloisField p 1 ≃ₐ[ZMod p] ZMod p := GaloisField.equivZmodP p
  have hx : x = (e x) • (1 : GaloisField p 1) :=
    e.injective (by rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, map_one, mul_one]; rfl)
  conv_lhs => rw [hx, map_smul]
  simp only [Units.val_mk0, AlgEquiv.coe_refl, id_eq]
  conv_rhs => rw [hx, Algebra.smul_def, mul_one, mul_comm, ← Algebra.smul_def]

/-- Exact cardinality $|\Gamma\mathrm{L}_1(\mathbb{F}_{p^d})| = (p^d - 1) d$ for every prime $p$
and $d \ge 1$. -/
theorem natCard_semilinearOne_galoisField (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    Nat.card (semilinearOne (ZMod p) (GaloisField p d)) = (p ^ d - 1) * d := by
  classical
  have hd0 : d ≠ 0 := by omega
  rw [← Nat.card_congr (semilinearOneEquivProd (ZMod p) (GaloisField p d)), Nat.card_prod]
  have hunits : Nat.card (GaloisField p d)ˣ = p ^ d - 1 := by
    let _ : Fintype (GaloisField p d) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card p d hd0]
  rw [hunits, IsGalois.card_aut_eq_finrank, GaloisField.finrank p hd0]

/-- Hering's infinite families of transitive linear groups on $\mathbb{F}_p^d$:
$\Gamma\mathrm{L}_1(\mathbb{F}_{p^d})$, $\mathrm{SL}_a(\mathbb{F}_{p^f}) \trianglelefteq G_0$,
$\mathrm{Sp}_{2a}(\mathbb{F}_{p^f})' \trianglelefteq G_0$, or $G_2(2^f)' \trianglelefteq G_0$
(with $G_2(2)' \cong {}^2 A_2(3)$ at $f = 1$). -/
@[expose] def IsHeringInfiniteFamily (p d : ℕ) [Fact p.Prime]
    (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))) : Prop :=
  (∃ e : (Fin d → ZMod p) ≃ₗ[ZMod p] GaloisField p d,
    ∀ g ∈ G₀, (e.symm.trans g).trans e ∈ semilinearOne (ZMod p) (GaloisField p d)) ∨
  (∃ (a f : ℕ), 2 ≤ a ∧ 1 ≤ f ∧ d = a * f ∧
    Nat.card G₀ ∣ Nat.card (GL (Fin a) (GaloisField p f)) * f ∧
    ∃ N : Subgroup G₀, N.Normal ∧
      Nonempty (N ≃* Matrix.SpecialLinearGroup (Fin a) (GaloisField p f))) ∨
  (∃ (a f : ℕ), 2 ≤ a ∧ 1 ≤ f ∧ d = 2 * a * f ∧
    Nat.card G₀ ∣ (p ^ f - 1) * Nat.card (Matrix.symplecticGroup (Fin a) (GaloisField p f)) * f ∧
    ∃ N : Subgroup G₀, N.Normal ∧
      Nonempty (N ≃* commutator (Matrix.symplecticGroup (Fin a) (GaloisField p f)))) ∨
  (p = 2 ∧ ∃ (f : ℕ) (hf : 1 ≤ f), d = 6 * f ∧
    Nat.card G₀ ∣ (2 ^ f - 1) *
      (TauCeti.LieTypeIndex.G2 ⟨2, f, Nat.prime_two, by omega⟩).chevalleyOrder * f ∧
    ∃ N : Subgroup G₀, N.Normal ∧
      ((f = 1 ∧ Nonempty (N ≃* (PaperLib.ValidLieTypeIndex.psuThree
          ⟨3, 1, Nat.prime_three, Nat.one_pos⟩
          (by rw [TauCeti.PrimePower.card_def]; norm_num)).Group)) ∨
        (∃ hf2 : 2 ≤ f, Nonempty (N ≃* (PaperLib.ValidLieTypeIndex.g2Two f hf2).Group))))

/-- Hering's sporadic extraspecial-normalizer and nonsolvable exceptional transitive linear classes
on $\mathbb{F}_p^d$: extraspecial normalizers at $p^d \in \{3^2, 5^2, 7^2, 11^2, 23^2, 3^4\}$,
and nonsolvable exceptional groups with perfect core $G_0^{(\infty)} = \bigcap_n G_0^{(n)}$
at $p^d \in \{11^2, 19^2, 29^2, 59^2, 3^4, 2^4, 3^6\}$. -/
@[expose] def IsHeringSporadic (p d : ℕ)
    (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))) : Prop :=
  (((p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 23) ∧ d = 2 ∧ Group.IsSolvable G₀ ∧
      Nat.card G₀ ∣ 24 * (p - 1)) ∨
    (p = 3 ∧ d = 4 ∧ Nat.card G₀ ∣ 3840 ∧ ∃ (R : Subgroup G₀) (_ : R.Normal), Nat.card R = 32 ∧
      (Group.IsSolvable G₀ ∨ Nonempty ((G₀ ⧸ R) ≃* alternatingGroup (Fin 5)) ∨
        Nonempty ((G₀ ⧸ R) ≃* Equiv.Perm (Fin 5))))) ∨
  (((p = 11 ∨ p = 19 ∨ p = 29 ∨ p = 59) ∧ d = 2 ∧ Nat.card G₀ ∣ 60 * (p ^ 2 - 1) ∧
      Nonempty (↥(⨅ n : ℕ, Subgroup.derivedSeries G₀ n) ≃*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) ∨
    (p = 3 ∧ d = 4 ∧ Nat.card G₀ ∣ 960 ∧
      Nonempty (↥(⨅ n : ℕ, Subgroup.derivedSeries G₀ n) ≃*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) ∨
    (p = 2 ∧ d = 4 ∧
      (Nonempty (G₀ ≃* alternatingGroup (Fin 7)) ∨ Nonempty (G₀ ≃* alternatingGroup (Fin 6)))) ∨
    (p = 3 ∧ d = 4 ∧ Nat.card G₀ ∣ 2880 ∧
      Nonempty ((↥(⨅ n : ℕ, Subgroup.derivedSeries G₀ n) ⧸
          Subgroup.center ↥(⨅ n : ℕ, Subgroup.derivedSeries G₀ n)) ≃*
        alternatingGroup (Fin 6))) ∨
    (p = 3 ∧ d = 6 ∧ Nonempty (G₀ ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 13))))

/-- Hering's full classification predicate on a subgroup $G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$. -/
@[expose] def IsHeringTransitiveLinear (p d : ℕ) [Fact p.Prime]
    (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))) : Prop :=
  IsHeringInfiniteFamily p d G₀ ∨ IsHeringSporadic p d G₀

/-- Characterization unfolding `PaperLib.LinearEquiv.IsHeringTransitiveLinear`. -/
@[grind =]
theorem isHeringTransitiveLinear_iff (p d : ℕ) [Fact p.Prime]
    (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))) :
    IsHeringTransitiveLinear p d G₀ ↔
      IsHeringInfiniteFamily p d G₀ ∨ IsHeringSporadic p d G₀ := Iff.rfl

end LinearEquiv

namespace MulAction

/-- Hering affine $2$-transitive decomposition of $(G, \Omega)$: permutation-isomorphism to
$\mathbb{F}_p^d \rtimes G_0 \le \mathrm{AGL}_d(\mathbb{F}_p)$ with $G_0$ transitive on
$\mathbb{F}_p^d \setminus \{0\}$ and in Hering's classification list. -/
@[expose] def HasHeringAffineDecomposition (G Ω : Type*) [Group G] [_root_.MulAction G Ω] : Prop :=
  ∃ (p d : ℕ) (hp : p.Prime) (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),
    1 ≤ d ∧ Nat.card Ω = p ^ d ∧
    (∀ u w : Fin d → ZMod p, u ≠ 0 → w ≠ 0 →
      ∃ g₀ : G₀, (g₀ : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) u = w) ∧
    (have : Fact p.Prime := ⟨hp⟩; PaperLib.LinearEquiv.IsHeringTransitiveLinear p d G₀) ∧
    ∃ (φ : G ≃* affineSemidirectSubgroup (ZMod p) (Fin d → ZMod p) G₀) (e : Ω ≃ (Fin d → ZMod p)),
      ∀ (g : G) (ω : Ω),
        e (g • ω) = (φ g : (Fin d → ZMod p) ≃ᵃ[ZMod p] (Fin d → ZMod p)) (e ω)

/-- Characterization unfolding `PaperLib.MulAction.HasHeringAffineDecomposition`. -/
@[grind =]
theorem hasHeringAffineDecomposition_iff (G Ω : Type*) [Group G] [_root_.MulAction G Ω] :
    HasHeringAffineDecomposition G Ω ↔
      ∃ (p d : ℕ) (hp : p.Prime) (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),
        1 ≤ d ∧ Nat.card Ω = p ^ d ∧
        (∀ u w : Fin d → ZMod p, u ≠ 0 → w ≠ 0 →
          ∃ g₀ : G₀, (g₀ : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) u = w) ∧
        (have : Fact p.Prime := ⟨hp⟩; PaperLib.LinearEquiv.IsHeringTransitiveLinear p d G₀) ∧
        ∃ (φ : G ≃* affineSemidirectSubgroup (ZMod p) (Fin d → ZMod p) G₀)
          (e : Ω ≃ (Fin d → ZMod p)), ∀ (g : G) (ω : Ω),
            e (g • ω) = (φ g : (Fin d → ZMod p) ≃ᵃ[ZMod p] (Fin d → ZMod p)) (e ω) := Iff.rfl

end MulAction

end PaperLib
