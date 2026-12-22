module

public import PaperLib.Algebra.NonAssociative.Leibniz.TripleSystem
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Representations, Semidirect Products, and Low-Degree Cohomology of Leibniz Triple Systems

This module develops Ma and Chen's representation theory and semidirect products for Leibniz
triple systems over arbitrary commutative rings, together with Wang, Chen, and Ma's low-degree
`(1, 3)`-cohomology theory:

- **Representations (`LeibnizTriple.Algebra.Rep`)**: triples of `R`-bilinear actions
  `l, m, r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)` satisfying the ten defining representation identities,
  including the trivial representation (`Rep.trivial`) and the adjoint representation
  (`Rep.adjoint`).
- **Semidirect products and `L`-modules**: the candidate semidirect trilinear bracket on `L × V`
  (`semidirectTriple`), the iff equivalence between the ten representation axioms and the Leibniz
  triple identities on `L × V` (`semidirectTriple_iff_rep`), the bundled semidirect product
  (`Rep.semidirect`), extraction (`Rep.ofSemidirect`), the split-extension module characterization
  (`IsLeibnizModule`, `Rep.isLeibnizModule_semidirect`, `exists_rep_of_isLeibnizModule`), and
  equivariance under inner right derivations (`Rep.innerRightDeriv_l`, `Rep.innerRightDeriv_m`,
  `Rep.innerRightDeriv_r`).
- **Low-degree `(1, 3)`-cohomology**: cochain spaces (`Rep.Cochain1`, `Rep.Cochain3`,
  `Rep.Cochain5`), coboundary operators (`Rep.coboundary1`, `Rep.coboundary3₁`,
  `Rep.coboundary3₂`), the square-zero identities (`Rep.coboundary3₁_coboundary1`,
  `Rep.coboundary3₂_coboundary1`), cocycle and coboundary submodules (`Rep.cocycle1`,
  `Rep.cocycle3`, `Rep.coboundary3Range`, `Rep.coboundary3Submodule`), cohomology `R`-modules
  (`Rep.Cohomology1`, `Rep.Cohomology3`), and the identification of adjoint `1`-cocycles with
  derivations (`Rep.mem_cocycle1_adjoint_iff_isDerivation`).

## Main declarations

- `LeibnizTriple.Algebra.Rep`, `LeibnizTriple.Algebra.Rep.trivial`,
  `LeibnizTriple.Algebra.Rep.adjoint`.
- `LeibnizTriple.Algebra.semidirectTriple`, `LeibnizTriple.Algebra.semidirectTriple_iff_rep`,
  `LeibnizTriple.Algebra.Rep.semidirect`, `LeibnizTriple.Algebra.Rep.ofSemidirect`.
- `LeibnizTriple.Algebra.IsLeibnizModule`, `LeibnizTriple.Algebra.Rep.isLeibnizModule_semidirect`,
  `LeibnizTriple.Algebra.exists_rep_of_isLeibnizModule`.
- `LeibnizTriple.Algebra.Rep.innerRightDeriv_semidirect_apply`,
  `LeibnizTriple.Algebra.Rep.innerRightDeriv_l`,
  `LeibnizTriple.Algebra.Rep.innerRightDeriv_m`, `LeibnizTriple.Algebra.Rep.innerRightDeriv_r`.
- `LeibnizTriple.Algebra.Rep.Cochain1`, `LeibnizTriple.Algebra.Rep.Cochain3`,
  `LeibnizTriple.Algebra.Rep.Cochain5`, `LeibnizTriple.Algebra.Rep.coboundary1`,
  `LeibnizTriple.Algebra.Rep.coboundary3₁`, `LeibnizTriple.Algebra.Rep.coboundary3₂`,
  `LeibnizTriple.Algebra.Rep.cocycle1`, `LeibnizTriple.Algebra.Rep.cocycle3`,
  `LeibnizTriple.Algebra.Rep.coboundary3Range`, `LeibnizTriple.Algebra.Rep.coboundary3Submodule`,
  `LeibnizTriple.Algebra.Rep.Cohomology1`, `LeibnizTriple.Algebra.Rep.Cohomology3`,
  `LeibnizTriple.Algebra.Rep.mkCohomology3`,
  `LeibnizTriple.Algebra.Rep.mem_cocycle1_adjoint_iff_isDerivation`.

## References

* Xueru Wu, Yao Ma, Liangyun Chen, *Deformations of relative Rota-Baxter operators on Leibniz
  Triple Systems*, arXiv:2210.04589 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace LeibnizTriple.Algebra

/-! ### Representations, trivial representation, and adjoint representation -/

section RepDef

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- A representation `(l, m, r)` of a Leibniz triple system `𝒯` on an `R`-module `V`, consisting
of three `R`-bilinear maps `l, m, r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)` satisfying the ten defining
representation identities of Ma and Chen (2017). -/
@[ext]
structure Rep (𝒯 : Algebra R L) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- Left representation action `l(a, b) v` (modeling `{a, b, v}`). -/
  l : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)
  /-- Middle representation action `m(a, b) v` (modeling `{a, v, b}`). -/
  m : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)
  /-- Right representation action `r(a, b) v` (modeling `{v, a, b}`). -/
  r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)
  /-- Axiom 1: `l(a, {b, c, d}) = l({a, b, c}, d) - l({a, c, b}, d) - l({a, d, b}, c)
    + l({a, d, c}, b)`. -/
  ax1 : ∀ (a b c d : L) (v : V),
    l a (𝒯.triple b c d) v =
      l (𝒯.triple a b c) d v - l (𝒯.triple a c b) d v -
        l (𝒯.triple a d b) c v + l (𝒯.triple a d c) b v
  /-- Axiom 2: `m(a, d) (l(b, c) v) = m({a, b, c}, d) v - m({a, c, b}, d) v
    - r(c, d) (m(a, b) v) + r(b, d) (m(a, c) v)`. -/
  ax2 : ∀ (a b c d : L) (v : V),
    m a d (l b c v) =
      m (𝒯.triple a b c) d v - m (𝒯.triple a c b) d v -
        r c d (m a b v) + r b d (m a c v)
  /-- Axiom 3: `m(a, d) (m(b, c) v) = r(c, d) (l(a, b) v) - r(c, d) (m(a, b) v)
    - m({a, c, b}, d) v + r(b, d) (l(a, c) v)`. -/
  ax3 : ∀ (a b c d : L) (v : V),
    m a d (m b c v) =
      r c d (l a b v) - r c d (m a b v) -
        m (𝒯.triple a c b) d v + r b d (l a c v)
  /-- Axiom 4: `m(a, d) (r(b, c) v) = r(c, d) (m(a, b) v) - r(c, d) (l(a, b) v)
    - r(b, d) (l(a, c) v) + m({a, c, b}, d) v`. -/
  ax4 : ∀ (a b c d : L) (v : V),
    m a d (r b c v) =
      r c d (m a b v) - r c d (l a b v) -
        r b d (l a c v) + m (𝒯.triple a c b) d v
  /-- Axiom 5: `r({a, b, c}, d) v = r(c, d) (r(a, b) v) - r(c, d) (r(b, a) v)
    - r(b, d) (r(c, a) v) + r(a, d) (r(c, b) v)`. -/
  ax5 : ∀ (a b c d : L) (v : V),
    r (𝒯.triple a b c) d v =
      r c d (r a b v) - r c d (r b a v) -
        r b d (r c a v) + r a d (r c b v)
  /-- Axiom 6: `l(a, b) (l(c, d) v) = l({a, b, c}, d) v - l({a, b, d}, c) v
    - r(c, d) (l(a, b) v) + r(d, c) (l(a, b) v)`. -/
  ax6 : ∀ (a b c d : L) (v : V),
    l a b (l c d v) =
      l (𝒯.triple a b c) d v - l (𝒯.triple a b d) c v -
        r c d (l a b v) + r d c (l a b v)
  /-- Axiom 7: `l(a, b) (m(c, d) v) = m({a, b, c}, d) v - r(c, d) (l(a, b) v)
    - l({a, b, d}, c) v + m({a, b, d}, c) v`. -/
  ax7 : ∀ (a b c d : L) (v : V),
    l a b (m c d v) =
      m (𝒯.triple a b c) d v - r c d (l a b v) -
        l (𝒯.triple a b d) c v + m (𝒯.triple a b d) c v
  /-- Axiom 8: `l(a, b) (r(c, d) v) = r(c, d) (l(a, b) v) - m({a, b, c}, d) v
    - m({a, b, d}, c) v + l({a, b, d}, c) v`. -/
  ax8 : ∀ (a b c d : L) (v : V),
    l a b (r c d v) =
      r c d (l a b v) - m (𝒯.triple a b c) d v -
        m (𝒯.triple a b d) c v + l (𝒯.triple a b d) c v
  /-- Axiom 9: `m(a, {b, c, d}) v = r(c, d) (m(a, b) v) - r(b, d) (m(a, c) v)
    - r(b, c) (m(a, d) v) + r(c, b) (m(a, d) v)`. -/
  ax9 : ∀ (a b c d : L) (v : V),
    m a (𝒯.triple b c d) v =
      r c d (m a b v) - r b d (m a c v) -
        r b c (m a d v) + r c b (m a d v)
  /-- Axiom 10: `r(a, {b, c, d}) v = r(c, d) (r(a, b) v) - r(b, d) (r(a, c) v)
    - r(b, c) (r(a, d) v) + r(c, b) (r(a, d) v)`. -/
  ax10 : ∀ (a b c d : L) (v : V),
    r a (𝒯.triple b c d) v =
      r c d (r a b v) - r b d (r a c v) -
        r b c (r a d v) + r c b (r a d v)

/-- The trivial representation of `𝒯` on any `R`-module `V`, with all three actions zero. -/
def Rep.trivial (𝒯 : Algebra R L) (V : Type w) [AddCommGroup V] [Module R V] : 𝒯.Rep V where
  l := 0
  m := 0
  r := 0
  ax1 _ _ _ _ _ := by simp
  ax2 _ _ _ _ _ := by simp
  ax3 _ _ _ _ _ := by simp
  ax4 _ _ _ _ _ := by simp
  ax5 _ _ _ _ _ := by simp
  ax6 _ _ _ _ _ := by simp
  ax7 _ _ _ _ _ := by simp
  ax8 _ _ _ _ _ := by simp
  ax9 _ _ _ _ _ := by simp
  ax10 _ _ _ _ _ := by simp

/-- The adjoint representation of a Leibniz triple system `𝒯` on itself:
`l(a, b) c = {a, b, c}`, `m(a, b) c = {a, c, b}`, and `r(a, b) c = {c, a, b}`. -/
def Rep.adjoint (𝒯 : Algebra R L) : 𝒯.Rep L where
  l := 𝒯.triple
  m :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ 𝒯.triple a c b
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp }
  r :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ 𝒯.triple c a b
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp }
  ax1 a b c d v := 𝒯.triple_mid a b c d v
  ax2 a b c d v := 𝒯.triple_mid a b c v d
  ax3 a b c d v := 𝒯.triple_mid a b v c d
  ax4 a b c d v := 𝒯.triple_mid a v b c d
  ax5 a b c d v := 𝒯.triple_mid v a b c d
  ax6 a b c d v := 𝒯.triple_right a b c d v
  ax7 a b c d v := 𝒯.triple_right a b c v d
  ax8 a b c d v := 𝒯.triple_right a b v c d
  ax9 a b c d v := 𝒯.triple_right a v b c d
  ax10 a b c d v := 𝒯.triple_right v a b c d

@[simp, grind =]
theorem Rep.adjoint_l (𝒯 : Algebra R L) (a b c : L) :
    (Rep.adjoint 𝒯).l a b c = 𝒯.triple a b c := by rfl

@[simp, grind =]
theorem Rep.adjoint_m (𝒯 : Algebra R L) (a b c : L) :
    (Rep.adjoint 𝒯).m a b c = 𝒯.triple a c b := by rfl

@[simp, grind =]
theorem Rep.adjoint_r (𝒯 : Algebra R L) (a b c : L) :
    (Rep.adjoint 𝒯).r a b c = 𝒯.triple c a b := by rfl

end RepDef

/-! ### Semidirect products, Leibniz modules, and inner right derivations -/

section Representation

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

@[simp, grind =]
theorem Rep.trivial_l (𝒯 : Algebra R L) : (Rep.trivial 𝒯 V).l = 0 := by rfl

@[simp, grind =]
theorem Rep.trivial_m (𝒯 : Algebra R L) : (Rep.trivial 𝒯 V).m = 0 := by rfl

@[simp, grind =]
theorem Rep.trivial_r (𝒯 : Algebra R L) : (Rep.trivial 𝒯 V).r = 0 := by rfl

/-- `𝒯.Rep V` is inhabited by the trivial representation `Rep.trivial 𝒯 V`. -/
instance Rep.instInhabited (𝒯 : Algebra R L) : Inhabited (𝒯.Rep V) :=
  ⟨Rep.trivial 𝒯 V⟩

/-- Candidate semidirect trilinear bracket on `L × V` determined by three `R`-bilinear maps
`l, m, r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)`:
`{(x, u), (y, v), (z, w)} = ({x, y, z}, l(x, y) w + m(x, z) v + r(y, z) u)`. -/
def semidirectTriple (𝒯 : Algebra R L)
    (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)) :
    (L × V) →ₗ[R] (L × V) →ₗ[R] (L × V) →ₗ[R] (L × V) where
  toFun p :=
    { toFun := fun q ↦
        { toFun := fun s ↦
            (𝒯.triple p.1 q.1 s.1, l p.1 q.1 s.2 + m p.1 s.1 q.2 + r q.1 s.1 p.2)
          map_add' := fun _ _ ↦ by
            refine Prod.ext (by simp) ?_
            simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.add_apply]
            abel
          map_smul' := fun _ _ ↦ by ext <;> simp [smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        refine Prod.ext (by simp) ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add,
          Prod.fst_add, map_add]
        abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    refine Prod.ext (by simp) ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add,
      Prod.fst_add, map_add]
    abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [smul_add]

@[simp, grind =]
theorem semidirectTriple_fst (𝒯 : Algebra R L)
    (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)) (p q s : L × V) :
    (semidirectTriple 𝒯 l m r p q s).1 = 𝒯.triple p.1 q.1 s.1 := by rfl

@[simp, grind =]
theorem semidirectTriple_snd (𝒯 : Algebra R L)
    (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)) (p q s : L × V) :
    (semidirectTriple 𝒯 l m r p q s).2 =
      l p.1 q.1 s.2 + m p.1 s.1 q.2 + r q.1 s.1 p.2 := by rfl

/-- Semidirect-product characterization of representations (Ma and Chen, 2017): the trilinear
bracket `semidirectTriple 𝒯 l m r` on `L × V` satisfies the right and middle Leibniz triple
identities if and only if `(l, m, r)` satisfies the ten axioms of a representation `𝒯.Rep V`. -/
theorem semidirectTriple_iff_rep (𝒯 : Algebra R L)
    (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)) :
    ((∀ a b c d e : L × V,
        semidirectTriple 𝒯 l m r a b (semidirectTriple 𝒯 l m r c d e) =
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
            semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b d) c e -
            semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) c d +
            semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) d c) ∧
      (∀ a b c d e : L × V,
        semidirectTriple 𝒯 l m r a (semidirectTriple 𝒯 l m r b c d) e =
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
            semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a c b) d e -
            semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d b) c e +
            semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d c) b e)) ↔
      Nonempty { ρ : 𝒯.Rep V // ρ.l = l ∧ ρ.m = m ∧ ρ.r = r } := by
  constructor
  · rintro ⟨hr, hm⟩
    refine ⟨⟨⟨l, m, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩⟩
    · intro a b c d v
      simpa using congrArg Prod.snd (hm (a, 0) (b, 0) (c, 0) (d, 0) (0, v))
    · intro a b c d v
      simpa using congrArg Prod.snd (hm (a, 0) (b, 0) (c, 0) (0, v) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hm (a, 0) (b, 0) (0, v) (c, 0) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hm (a, 0) (0, v) (b, 0) (c, 0) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hm (0, v) (a, 0) (b, 0) (c, 0) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hr (a, 0) (b, 0) (c, 0) (d, 0) (0, v))
    · intro a b c d v
      simpa using congrArg Prod.snd (hr (a, 0) (b, 0) (c, 0) (0, v) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hr (a, 0) (b, 0) (0, v) (c, 0) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hr (a, 0) (0, v) (b, 0) (c, 0) (d, 0))
    · intro a b c d v
      simpa using congrArg Prod.snd (hr (0, v) (a, 0) (b, 0) (c, 0) (d, 0))
  · rintro ⟨⟨ρ, rfl, rfl, rfl⟩⟩
    constructor
    · intro a b c d e
      ext
      · exact 𝒯.triple_right a.1 b.1 c.1 d.1 e.1
      · simp only [semidirectTriple_snd, semidirectTriple_fst, Prod.snd_sub, Prod.snd_add,
          map_add]
        have h6 := ρ.ax6 a.1 b.1 c.1 d.1 e.2
        have h7 := ρ.ax7 a.1 b.1 c.1 e.1 d.2
        have h8 := ρ.ax8 a.1 b.1 d.1 e.1 c.2
        have h9 := ρ.ax9 a.1 c.1 d.1 e.1 b.2
        have h10 := ρ.ax10 b.1 c.1 d.1 e.1 a.2
        rw [h6, h7, h8, h9, h10]
        abel
    · intro a b c d e
      ext
      · exact 𝒯.triple_mid a.1 b.1 c.1 d.1 e.1
      · simp only [semidirectTriple_snd, semidirectTriple_fst, Prod.snd_sub, Prod.snd_add,
          map_add]
        have h1 := ρ.ax1 a.1 b.1 c.1 d.1 e.2
        have h2 := ρ.ax2 a.1 b.1 c.1 e.1 d.2
        have h3 := ρ.ax3 a.1 b.1 d.1 e.1 c.2
        have h4 := ρ.ax4 a.1 c.1 d.1 e.1 b.2
        have h5 := ρ.ax5 b.1 c.1 d.1 e.1 a.2
        rw [h1, h2, h3, h4, h5]
        abel

/-- The semidirect product Leibniz triple system on `L × V` associated to a representation `ρ`. -/
def Rep.semidirect {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Algebra R (L × V) where
  triple := semidirectTriple 𝒯 ρ.l ρ.m ρ.r
  triple_right := ((semidirectTriple_iff_rep 𝒯 ρ.l ρ.m ρ.r).mpr ⟨⟨ρ, rfl, rfl, rfl⟩⟩).1
  triple_mid := ((semidirectTriple_iff_rep 𝒯 ρ.l ρ.m ρ.r).mpr ⟨⟨ρ, rfl, rfl, rfl⟩⟩).2

/-- Definitional unfolding of the ternary bracket on `ρ.semidirect`. -/
theorem Rep.semidirect_triple_def {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    ρ.semidirect.triple = semidirectTriple 𝒯 ρ.l ρ.m ρ.r := by rfl

@[simp, grind =]
theorem Rep.semidirect_triple_fst {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (p q s : L × V) :
    (ρ.semidirect.triple p q s).1 = 𝒯.triple p.1 q.1 s.1 := by rfl

@[simp, grind =]
theorem Rep.semidirect_triple_snd {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (p q s : L × V) :
    (ρ.semidirect.triple p q s).2 =
      ρ.l p.1 q.1 s.2 + ρ.m p.1 s.1 q.2 + ρ.r q.1 s.1 p.2 := by rfl

/-- Extract a representation of `𝒯` on `V` from proofs that `semidirectTriple 𝒯 l m r` satisfies
the right and middle Leibniz triple identities on `L × V`. -/
def Rep.ofSemidirect {𝒯 : Algebra R L}
    (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V))
    (h_right : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a b (semidirectTriple 𝒯 l m r c d e) =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b d) c e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) c d +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) d c)
    (h_mid : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a (semidirectTriple 𝒯 l m r b c d) e =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a c b) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d b) c e +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d c) b e) :
    𝒯.Rep V where
  l := l
  m := m
  r := r
  ax1 a b c d v := by simpa using congrArg Prod.snd (h_mid (a, 0) (b, 0) (c, 0) (d, 0) (0, v))
  ax2 a b c d v := by simpa using congrArg Prod.snd (h_mid (a, 0) (b, 0) (c, 0) (0, v) (d, 0))
  ax3 a b c d v := by simpa using congrArg Prod.snd (h_mid (a, 0) (b, 0) (0, v) (c, 0) (d, 0))
  ax4 a b c d v := by simpa using congrArg Prod.snd (h_mid (a, 0) (0, v) (b, 0) (c, 0) (d, 0))
  ax5 a b c d v := by simpa using congrArg Prod.snd (h_mid (0, v) (a, 0) (b, 0) (c, 0) (d, 0))
  ax6 a b c d v := by simpa using congrArg Prod.snd (h_right (a, 0) (b, 0) (c, 0) (d, 0) (0, v))
  ax7 a b c d v := by simpa using congrArg Prod.snd (h_right (a, 0) (b, 0) (c, 0) (0, v) (d, 0))
  ax8 a b c d v := by simpa using congrArg Prod.snd (h_right (a, 0) (b, 0) (0, v) (c, 0) (d, 0))
  ax9 a b c d v := by simpa using congrArg Prod.snd (h_right (a, 0) (0, v) (b, 0) (c, 0) (d, 0))
  ax10 a b c d v := by simpa using congrArg Prod.snd (h_right (0, v) (a, 0) (b, 0) (c, 0) (d, 0))

@[simp, grind =]
theorem Rep.ofSemidirect_l {𝒯 : Algebra R L} (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V))
    (h_right : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a b (semidirectTriple 𝒯 l m r c d e) =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b d) c e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) c d +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) d c)
    (h_mid : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a (semidirectTriple 𝒯 l m r b c d) e =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a c b) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d b) c e +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d c) b e) :
    (Rep.ofSemidirect l m r h_right h_mid).l = l := by rfl

@[simp, grind =]
theorem Rep.ofSemidirect_m {𝒯 : Algebra R L} (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V))
    (h_right : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a b (semidirectTriple 𝒯 l m r c d e) =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b d) c e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) c d +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) d c)
    (h_mid : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a (semidirectTriple 𝒯 l m r b c d) e =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a c b) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d b) c e +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d c) b e) :
    (Rep.ofSemidirect l m r h_right h_mid).m = m := by rfl

@[simp, grind =]
theorem Rep.ofSemidirect_r {𝒯 : Algebra R L} (l m r : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V))
    (h_right : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a b (semidirectTriple 𝒯 l m r c d e) =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b d) c e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) c d +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b e) d c)
    (h_mid : ∀ a b c d e : L × V,
      semidirectTriple 𝒯 l m r a (semidirectTriple 𝒯 l m r b c d) e =
        semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a b c) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a c b) d e -
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d b) c e +
          semidirectTriple 𝒯 l m r (semidirectTriple 𝒯 l m r a d c) b e) :
    (Rep.ofSemidirect l m r h_right h_mid).r = r := by rfl

/-- Ma and Chen's split-extension characterization of an `L`-module: a Leibniz triple system
structure `𝒮` on `L × V` makes `V` an `L`-module for `𝒯` if `L × {0}` is a subsystem agreeing
with `𝒯`, any ternary bracket with at least one entry in `{0} × V` lies in `{0} × V`, and any
ternary bracket with at least two entries in `{0} × V` vanishes. -/
def IsLeibnizModule (𝒯 : Algebra R L) (𝒮 : Algebra R (L × V)) : Prop :=
  (∀ x y z : L, 𝒮.triple (x, 0) (y, 0) (z, 0) = (𝒯.triple x y z, 0)) ∧
  (∀ x y : L, ∀ w : V, (𝒮.triple (x, 0) (y, 0) (0, w)).1 = 0 ∧
    (𝒮.triple (x, 0) (0, w) (y, 0)).1 = 0 ∧ (𝒮.triple (0, w) (x, 0) (y, 0)).1 = 0) ∧
  (∀ x : L, ∀ u v : V, 𝒮.triple (x, 0) (0, u) (0, v) = 0 ∧
    𝒮.triple (0, u) (x, 0) (0, v) = 0 ∧ 𝒮.triple (0, u) (0, v) (x, 0) = 0) ∧
  (∀ u v w : V, 𝒮.triple (0, u) (0, v) (0, w) = 0)

/-- Definitional unfolding of `Algebra.IsLeibnizModule`. -/
theorem isLeibnizModule_def (𝒯 : Algebra R L) (𝒮 : Algebra R (L × V)) :
    𝒯.IsLeibnizModule 𝒮 =
      ((∀ x y z : L, 𝒮.triple (x, 0) (y, 0) (z, 0) = (𝒯.triple x y z, 0)) ∧
      (∀ x y : L, ∀ w : V, (𝒮.triple (x, 0) (y, 0) (0, w)).1 = 0 ∧
        (𝒮.triple (x, 0) (0, w) (y, 0)).1 = 0 ∧ (𝒮.triple (0, w) (x, 0) (y, 0)).1 = 0) ∧
      (∀ x : L, ∀ u v : V, 𝒮.triple (x, 0) (0, u) (0, v) = 0 ∧
        𝒮.triple (0, u) (x, 0) (0, v) = 0 ∧ 𝒮.triple (0, u) (0, v) (x, 0) = 0) ∧
      (∀ u v w : V, 𝒮.triple (0, u) (0, v) (0, w) = 0)) := by
  rfl

@[simp, grind =]
theorem isLeibnizModule_iff (𝒯 : Algebra R L) (𝒮 : Algebra R (L × V)) :
    𝒯.IsLeibnizModule 𝒮 ↔
      ((∀ x y z : L, 𝒮.triple (x, 0) (y, 0) (z, 0) = (𝒯.triple x y z, 0)) ∧
      (∀ x y : L, ∀ w : V, (𝒮.triple (x, 0) (y, 0) (0, w)).1 = 0 ∧
        (𝒮.triple (x, 0) (0, w) (y, 0)).1 = 0 ∧ (𝒮.triple (0, w) (x, 0) (y, 0)).1 = 0) ∧
      (∀ x : L, ∀ u v : V, 𝒮.triple (x, 0) (0, u) (0, v) = 0 ∧
        𝒮.triple (0, u) (x, 0) (0, v) = 0 ∧ 𝒮.triple (0, u) (0, v) (x, 0) = 0) ∧
      (∀ u v w : V, 𝒮.triple (0, u) (0, v) (0, w) = 0)) := by
  rfl

/-- The semidirect product `ρ.semidirect` of any representation `ρ : 𝒯.Rep V` satisfies the
`L`-module conditions `Algebra.IsLeibnizModule`. -/
theorem Rep.isLeibnizModule_semidirect {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    𝒯.IsLeibnizModule ρ.semidirect := by
  refine ⟨fun _ _ _ ↦ by ext <;> simp, fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩,
    fun _ _ _ ↦ ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp⟩,
    fun _ _ _ ↦ by ext <;> simp⟩

/-- Conversely, every Leibniz triple system `𝒮` on `L × V` satisfying `Algebra.IsLeibnizModule`
splits as `ρ.semidirect` for an induced representation `ρ : 𝒯.Rep V`. -/
theorem exists_rep_of_isLeibnizModule {𝒯 : Algebra R L}
    {𝒮 : Algebra R (L × V)} (hmod : 𝒯.IsLeibnizModule 𝒮) :
    ∃ ρ : 𝒯.Rep V, ρ.semidirect = 𝒮 := by
  rcases hmod with ⟨h1, h2, h3, h4⟩
  let ιL : L →ₗ[R] L × V := LinearMap.inl R L V
  let ιV : V →ₗ[R] L × V := LinearMap.inr R L V
  let πV : L × V →ₗ[R] V := LinearMap.snd R L V
  let lMap : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ πV.comp ((𝒮.triple (ιL x) (ιL y)).comp ιV)
          map_add' := fun _ _ ↦ by ext w; simp [map_add]
          map_smul' := fun _ _ ↦ by ext w; simp }
      map_add' := fun _ _ ↦ by ext y w; simp [map_add]
      map_smul' := fun _ _ ↦ by ext y w; simp }
  let mMap : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V) :=
    { toFun := fun x ↦
        { toFun := fun z ↦
            πV.comp ((LinearMap.flip (𝒮.triple (ιL x))).comp ιL z |>.comp ιV)
          map_add' := fun _ _ ↦ by ext v; simp [map_add]
          map_smul' := fun _ _ ↦ by ext v; simp }
      map_add' := fun _ _ ↦ by ext z v; simp [map_add]
      map_smul' := fun _ _ ↦ by ext z v; simp }
  let rMap : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V) :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            πV.comp ((LinearMap.flip (LinearMap.flip 𝒮.triple (ιL y)) (ιL z)).comp ιV)
          map_add' := fun _ _ ↦ by ext u; simp [map_add]
          map_smul' := fun _ _ ↦ by ext u; simp }
      map_add' := fun _ _ ↦ by ext z u; simp [map_add]
      map_smul' := fun _ _ ↦ by ext z u; simp }
  have htriple : ∀ p q s : L × V,
      𝒮.triple p q s = semidirectTriple 𝒯 lMap mMap rMap p q s := by
    intro ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩
    have hp : (x, u) = (x, (0 : V)) + ((0 : L), u) := by ext <;> simp
    have hq : (y, v) = (y, (0 : V)) + ((0 : L), v) := by ext <;> simp
    have hs : (z, w) = (z, (0 : V)) + ((0 : L), w) := by ext <;> simp
    conv_lhs => rw [hp, hq, hs]
    simp only [map_add, LinearMap.add_apply, (h3 x v w).1, (h3 y u w).2.1, (h3 z u v).2.2,
      h4 u v w, add_zero]
    ext
    · simp only [Prod.fst_add, h1 x y z, (h2 x y w).1, (h2 x z v).2.1, (h2 y z u).2.2,
        add_zero, semidirectTriple_fst]
    · simp only [Prod.snd_add, h1 x y z, zero_add, semidirectTriple_snd]
      change (𝒮.triple (0, u) (y, 0) (z, 0)).2 + (𝒮.triple (x, 0) (0, v) (z, 0)).2 +
          (𝒮.triple (x, 0) (y, 0) (0, w)).2 =
        (𝒮.triple (x, 0) (y, 0) (0, w)).2 + (𝒮.triple (x, 0) (0, v) (z, 0)).2 +
          (𝒮.triple (0, u) (y, 0) (z, 0)).2
      abel
  refine ⟨Rep.ofSemidirect lMap mMap rMap
    (fun a b c d e ↦ by simp only [← htriple]; exact 𝒮.triple_right a b c d e)
    (fun a b c d e ↦ by simp only [← htriple]; exact 𝒮.triple_mid a b c d e), ?_⟩
  apply Algebra.ext
  exact LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ LinearMap.ext fun s ↦ (htriple p q s).symm

/-- Action of the inner right derivation `innerRightDeriv (a, 0) (b, 0)` on the semidirect product
`L × V` equals `(𝒯.innerRightDeriv a b, ρ.r b a - ρ.r a b)`. -/
theorem Rep.innerRightDeriv_semidirect_apply {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (a b : L) (x : L) (u : V) :
    ρ.semidirect.innerRightDeriv (a, 0) (b, 0) (x, u) =
      (𝒯.innerRightDeriv a b x, ρ.r b a u - ρ.r a b u) := by
  ext <;> simp

/-- Equivariance of `ρ.l` under the inner right derivation pair
`(𝒯.innerRightDeriv a b, ρ.r b a - ρ.r a b)`. -/
theorem Rep.innerRightDeriv_l {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (a b x y : L) (w : V) :
    (ρ.r b a - ρ.r a b) (ρ.l x y w) =
      ρ.l (𝒯.innerRightDeriv a b x) y w + ρ.l x (𝒯.innerRightDeriv a b y) w +
        ρ.l x y ((ρ.r b a - ρ.r a b) w) := by
  have h := (isDerivation_iff _ _).mp
    (ρ.semidirect.isDerivation_innerRightDeriv (a, 0) (b, 0)) (x, 0) (y, 0) (0, w)
  have h' := congrArg Prod.snd h
  simpa using h'

/-- Equivariance of `ρ.m` under the inner right derivation pair
`(𝒯.innerRightDeriv a b, ρ.r b a - ρ.r a b)`. -/
theorem Rep.innerRightDeriv_m {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (a b x z : L) (v : V) :
    (ρ.r b a - ρ.r a b) (ρ.m x z v) =
      ρ.m (𝒯.innerRightDeriv a b x) z v + ρ.m x (𝒯.innerRightDeriv a b z) v +
        ρ.m x z ((ρ.r b a - ρ.r a b) v) := by
  have h := congrArg Prod.snd
    ((isDerivation_iff _ _).mp
      (ρ.semidirect.isDerivation_innerRightDeriv (a, 0) (b, 0)) (x, 0) (0, v) (z, 0))
  simp only [innerRightDeriv_apply, Prod.snd_sub, Prod.snd_add, Rep.semidirect_triple_fst,
    Rep.semidirect_triple_snd, map_zero, LinearMap.zero_apply, add_zero, zero_add,
    map_sub, LinearMap.sub_apply] at h ⊢
  rw [h]
  abel

/-- Equivariance of `ρ.r` under the inner right derivation pair
`(𝒯.innerRightDeriv a b, ρ.r b a - ρ.r a b)`. -/
theorem Rep.innerRightDeriv_r {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (a b y z : L) (u : V) :
    (ρ.r b a - ρ.r a b) (ρ.r y z u) =
      ρ.r (𝒯.innerRightDeriv a b y) z u + ρ.r y (𝒯.innerRightDeriv a b z) u +
        ρ.r y z ((ρ.r b a - ρ.r a b) u) := by
  have h := congrArg Prod.snd
    ((isDerivation_iff _ _).mp
      (ρ.semidirect.isDerivation_innerRightDeriv (a, 0) (b, 0)) (0, u) (y, 0) (z, 0))
  simp only [innerRightDeriv_apply, Prod.snd_sub, Prod.snd_add, Rep.semidirect_triple_fst,
    Rep.semidirect_triple_snd, map_zero, LinearMap.zero_apply, add_zero, zero_add,
    map_sub, LinearMap.sub_apply] at h ⊢
  rw [h]
  abel

end Representation

/-! ### Low-degree cohomology of Leibniz triple systems -/

namespace Rep

section Cochains

/-- Space of `1`-cochains `C¹(L, V) = Hom_R(L, V)`. -/
abbrev Cochain1 (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] : Type (max v w) :=
  L →ₗ[R] V

/-- Space of `3`-cochains `C³(L, V)` represented as curried `R`-trilinear maps
`L →ₗ[R] L →ₗ[R] L →ₗ[R] V`. -/
abbrev Cochain3 (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] : Type (max v w) :=
  L →ₗ[R] L →ₗ[R] L →ₗ[R] V

/-- Space of `5`-cochains `C⁵(L, V)` represented as curried `R`-`5`-linear maps. -/
abbrev Cochain5 (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] : Type (max v w) :=
  L →ₗ[R] L →ₗ[R] L →ₗ[R] L →ₗ[R] L →ₗ[R] V

end Cochains

section Cohomology

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- The `1`-coboundary operator `δ¹ : C¹(L, V) →ₗ[R] C³(L, V)` of Wang, Chen, and Ma (2019)
for a Leibniz triple system `𝒯` with coefficients in a representation `ρ`:
`δ¹ f (x₁, x₂, x₃) = r(x₂, x₃) f(x₁) + m(x₁, x₃) f(x₂) + l(x₁, x₂) f(x₃) - f({x₁, x₂, x₃})`. -/
def coboundary1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Cochain1 R L V →ₗ[R] Cochain3 R L V where
  toFun f :=
    { toFun := fun x₁ ↦
        { toFun := fun x₂ ↦
            { toFun := fun x₃ ↦
                ρ.r x₂ x₃ (f x₁) + ρ.m x₁ x₃ (f x₂) + ρ.l x₁ x₂ (f x₃) -
                  f (𝒯.triple x₁ x₂ x₃)
              map_add' := fun _ _ ↦ by simp; abel
              map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [smul_add, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [smul_add, smul_sub]

@[simp, grind =]
theorem coboundary1_apply {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (f : Cochain1 R L V) (x₁ x₂ x₃ : L) :
    ρ.coboundary1 f x₁ x₂ x₃ =
      ρ.r x₂ x₃ (f x₁) + ρ.m x₁ x₃ (f x₂) + ρ.l x₁ x₂ (f x₃) - f (𝒯.triple x₁ x₂ x₃) := by
  rfl

private def coboundary3₁Eval {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (f : Cochain3 R L V) (x₁ x₂ x₃ x₄ x₅ : L) : V :=
  f x₁ x₂ (𝒯.triple x₃ x₄ x₅) - f (𝒯.triple x₁ x₂ x₃) x₄ x₅ +
    f (𝒯.triple x₁ x₂ x₄) x₃ x₅ + f (𝒯.triple x₁ x₂ x₅) x₃ x₄ -
    f (𝒯.triple x₁ x₂ x₅) x₄ x₃ + ρ.l x₁ x₂ (f x₃ x₄ x₅) -
    ρ.r x₄ x₅ (f x₁ x₂ x₃) + ρ.r x₃ x₅ (f x₁ x₂ x₄) +
    ρ.r x₃ x₄ (f x₁ x₂ x₅) - ρ.r x₄ x₃ (f x₁ x₂ x₅)

private def coboundary3₂Eval {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (f : Cochain3 R L V) (x₁ x₂ x₃ x₄ x₅ : L) : V :=
  f x₁ (𝒯.triple x₂ x₃ x₄) x₅ - f (𝒯.triple x₁ x₂ x₃) x₄ x₅ +
    f (𝒯.triple x₁ x₃ x₂) x₄ x₅ + f (𝒯.triple x₁ x₄ x₂) x₃ x₅ -
    f (𝒯.triple x₁ x₄ x₃) x₂ x₅ + ρ.m x₁ x₅ (f x₂ x₃ x₄) -
    ρ.r x₄ x₅ (f x₁ x₂ x₃) + ρ.r x₄ x₅ (f x₁ x₃ x₂) +
    ρ.r x₃ x₅ (f x₁ x₄ x₂) - ρ.r x₂ x₅ (f x₁ x₄ x₃)

private def mkCochain5 (F : L → L → L → L → L → V)
    (ha5 : ∀ x₁ x₂ x₃ x₄ a b, F x₁ x₂ x₃ x₄ (a + b) = F x₁ x₂ x₃ x₄ a + F x₁ x₂ x₃ x₄ b)
    (hs5 : ∀ x₁ x₂ x₃ x₄ (c : R) a, F x₁ x₂ x₃ x₄ (c • a) = c • F x₁ x₂ x₃ x₄ a)
    (ha4 : ∀ x₁ x₂ x₃ a b x₅, F x₁ x₂ x₃ (a + b) x₅ = F x₁ x₂ x₃ a x₅ + F x₁ x₂ x₃ b x₅)
    (hs4 : ∀ x₁ x₂ x₃ (c : R) a x₅, F x₁ x₂ x₃ (c • a) x₅ = c • F x₁ x₂ x₃ a x₅)
    (ha3 : ∀ x₁ x₂ a b x₄ x₅, F x₁ x₂ (a + b) x₄ x₅ = F x₁ x₂ a x₄ x₅ + F x₁ x₂ b x₄ x₅)
    (hs3 : ∀ x₁ x₂ (c : R) a x₄ x₅, F x₁ x₂ (c • a) x₄ x₅ = c • F x₁ x₂ a x₄ x₅)
    (ha2 : ∀ x₁ a b x₃ x₄ x₅, F x₁ (a + b) x₃ x₄ x₅ = F x₁ a x₃ x₄ x₅ + F x₁ b x₃ x₄ x₅)
    (hs2 : ∀ x₁ (c : R) a x₃ x₄ x₅, F x₁ (c • a) x₃ x₄ x₅ = c • F x₁ a x₃ x₄ x₅)
    (ha1 : ∀ a b x₂ x₃ x₄ x₅, F (a + b) x₂ x₃ x₄ x₅ = F a x₂ x₃ x₄ x₅ + F b x₂ x₃ x₄ x₅)
    (hs1 : ∀ (c : R) a x₂ x₃ x₄ x₅, F (c • a) x₂ x₃ x₄ x₅ = c • F a x₂ x₃ x₄ x₅) :
    Cochain5 R L V where
  toFun x₁ :=
    { toFun := fun x₂ ↦
        { toFun := fun x₃ ↦
            { toFun := fun x₄ ↦
                { toFun := fun x₅ ↦ F x₁ x₂ x₃ x₄ x₅
                  map_add' := ha5 x₁ x₂ x₃ x₄
                  map_smul' := hs5 x₁ x₂ x₃ x₄ }
              map_add' := fun a b ↦ LinearMap.ext fun x₅ ↦ ha4 x₁ x₂ x₃ a b x₅
              map_smul' := fun c a ↦ LinearMap.ext fun x₅ ↦ hs4 x₁ x₂ x₃ c a x₅ }
          map_add' := fun a b ↦ LinearMap.ext fun x₄ ↦ LinearMap.ext fun x₅ ↦
            ha3 x₁ x₂ a b x₄ x₅
          map_smul' := fun c a ↦ LinearMap.ext fun x₄ ↦ LinearMap.ext fun x₅ ↦
            hs3 x₁ x₂ c a x₄ x₅ }
      map_add' := fun a b ↦ LinearMap.ext fun x₃ ↦ LinearMap.ext fun x₄ ↦
        LinearMap.ext fun x₅ ↦ ha2 x₁ a b x₃ x₄ x₅
      map_smul' := fun c a ↦ LinearMap.ext fun x₃ ↦ LinearMap.ext fun x₄ ↦
        LinearMap.ext fun x₅ ↦ hs2 x₁ c a x₃ x₄ x₅ }
  map_add' a b := LinearMap.ext fun x₂ ↦ LinearMap.ext fun x₃ ↦ LinearMap.ext fun x₄ ↦
    LinearMap.ext fun x₅ ↦ ha1 a b x₂ x₃ x₄ x₅
  map_smul' c a := LinearMap.ext fun x₂ ↦ LinearMap.ext fun x₃ ↦ LinearMap.ext fun x₄ ↦
    LinearMap.ext fun x₅ ↦ hs1 c a x₂ x₃ x₄ x₅

private theorem mkCochain5_apply (F : L → L → L → L → L → V)
    (ha5 hs5 ha4 hs4 ha3 hs3 ha2 hs2 ha1 hs1) (x₁ x₂ x₃ x₄ x₅ : L) :
    (mkCochain5 (R := R) F ha5 hs5 ha4 hs4 ha3 hs3 ha2 hs2 ha1 hs1) x₁ x₂ x₃ x₄ x₅ =
      F x₁ x₂ x₃ x₄ x₅ := rfl

/-- First component `δ³₁ : C³(L, V) →ₗ[R] C⁵(L, V)` of the `3`-coboundary operator. -/
def coboundary3₁ {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Cochain3 R L V →ₗ[R] Cochain5 R L V where
  toFun f := mkCochain5 (coboundary3₁Eval ρ f)
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₁Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₁Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₁Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₁Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₁Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₁Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₁Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₁Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₁Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₁Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
  map_add' _ _ := by
    ext x₁ x₂ x₃ x₄ x₅
    simp only [LinearMap.add_apply, mkCochain5_apply, coboundary3₁Eval, map_add]
    abel
  map_smul' _ _ := by
    ext x₁ x₂ x₃ x₄ x₅
    simp only [LinearMap.smul_apply, RingHom.id_apply, mkCochain5_apply, coboundary3₁Eval,
      map_smul, smul_add, smul_sub]

@[simp, grind =]
theorem coboundary3₁_apply {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (f : Cochain3 R L V) (x₁ x₂ x₃ x₄ x₅ : L) :
    ρ.coboundary3₁ f x₁ x₂ x₃ x₄ x₅ =
      f x₁ x₂ (𝒯.triple x₃ x₄ x₅) - f (𝒯.triple x₁ x₂ x₃) x₄ x₅ +
        f (𝒯.triple x₁ x₂ x₄) x₃ x₅ + f (𝒯.triple x₁ x₂ x₅) x₃ x₄ -
        f (𝒯.triple x₁ x₂ x₅) x₄ x₃ + ρ.l x₁ x₂ (f x₃ x₄ x₅) -
        ρ.r x₄ x₅ (f x₁ x₂ x₃) + ρ.r x₃ x₅ (f x₁ x₂ x₄) +
        ρ.r x₃ x₄ (f x₁ x₂ x₅) - ρ.r x₄ x₃ (f x₁ x₂ x₅) := by
  rfl

/-- Second component `δ³₂ : C³(L, V) →ₗ[R] C⁵(L, V)` of the `3`-coboundary operator. -/
def coboundary3₂ {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Cochain3 R L V →ₗ[R] Cochain5 R L V where
  toFun f := mkCochain5 (coboundary3₂Eval ρ f)
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₂Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₂Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₂Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₂Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₂Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₂Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₂Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₂Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ _ _ _ ↦ by simp only [coboundary3₂Eval, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by
      simp only [coboundary3₂Eval, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
  map_add' _ _ := by
    ext x₁ x₂ x₃ x₄ x₅
    simp only [LinearMap.add_apply, mkCochain5_apply, coboundary3₂Eval, map_add]
    abel
  map_smul' _ _ := by
    ext x₁ x₂ x₃ x₄ x₅
    simp only [LinearMap.smul_apply, RingHom.id_apply, mkCochain5_apply, coboundary3₂Eval,
      map_smul, smul_add, smul_sub]

@[simp, grind =]
theorem coboundary3₂_apply {𝒯 : Algebra R L} (ρ : 𝒯.Rep V)
    (f : Cochain3 R L V) (x₁ x₂ x₃ x₄ x₅ : L) :
    ρ.coboundary3₂ f x₁ x₂ x₃ x₄ x₅ =
      f x₁ (𝒯.triple x₂ x₃ x₄) x₅ - f (𝒯.triple x₁ x₂ x₃) x₄ x₅ +
        f (𝒯.triple x₁ x₃ x₂) x₄ x₅ + f (𝒯.triple x₁ x₄ x₂) x₃ x₅ -
        f (𝒯.triple x₁ x₄ x₃) x₂ x₅ + ρ.m x₁ x₅ (f x₂ x₃ x₄) -
        ρ.r x₄ x₅ (f x₁ x₂ x₃) + ρ.r x₄ x₅ (f x₁ x₃ x₂) +
        ρ.r x₃ x₅ (f x₁ x₄ x₂) - ρ.r x₂ x₅ (f x₁ x₄ x₃) := by
  rfl

/-- Square-zero identity `δ³₁ ∘ δ¹ = 0` for the cohomology of a Leibniz triple system. -/
@[simp]
theorem coboundary3₁_coboundary1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (f : Cochain1 R L V) :
    ρ.coboundary3₁ (ρ.coboundary1 f) = 0 := by
  ext x₁ x₂ x₃ x₄ x₅
  simp only [coboundary3₁_apply, coboundary1_apply, LinearMap.zero_apply, map_sub, map_add]
  have hf := congrArg f (𝒯.triple_right x₁ x₂ x₃ x₄ x₅)
  simp only [map_add, map_sub] at hf
  have h6 := ρ.ax6 x₁ x₂ x₃ x₄ (f x₅)
  have h7 := ρ.ax7 x₁ x₂ x₃ x₅ (f x₄)
  have h8 := ρ.ax8 x₁ x₂ x₄ x₅ (f x₃)
  have h9 := ρ.ax9 x₁ x₃ x₄ x₅ (f x₂)
  have h10 := ρ.ax10 x₂ x₃ x₄ x₅ (f x₁)
  rw [hf, h6, h7, h8, h9, h10]
  abel

/-- Square-zero identity `δ³₂ ∘ δ¹ = 0` for the cohomology of a Leibniz triple system. -/
@[simp]
theorem coboundary3₂_coboundary1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (f : Cochain1 R L V) :
    ρ.coboundary3₂ (ρ.coboundary1 f) = 0 := by
  ext x₁ x₂ x₃ x₄ x₅
  simp only [coboundary3₂_apply, coboundary1_apply, LinearMap.zero_apply, map_sub, map_add]
  have hf := congrArg f (𝒯.triple_mid x₁ x₂ x₃ x₄ x₅)
  simp only [map_add, map_sub] at hf
  have h1 := ρ.ax1 x₁ x₂ x₃ x₄ (f x₅)
  have h2 := ρ.ax2 x₁ x₂ x₃ x₅ (f x₄)
  have h3 := ρ.ax3 x₁ x₂ x₄ x₅ (f x₃)
  have h4 := ρ.ax4 x₁ x₃ x₄ x₅ (f x₂)
  have h5 := ρ.ax5 x₂ x₃ x₄ x₅ (f x₁)
  rw [hf, h1, h2, h3, h4, h5]
  abel

/-- Submodule of `1`-cocycles `Z¹(L, V) = ker δ¹`. -/
def cocycle1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Submodule R (Cochain1 R L V) :=
  LinearMap.ker ρ.coboundary1

/-- Definitional unfolding of `Rep.cocycle1`. -/
theorem cocycle1_def {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    ρ.cocycle1 = LinearMap.ker ρ.coboundary1 := by rfl

@[simp, grind =]
theorem mem_cocycle1_iff {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) {f : Cochain1 R L V} :
    f ∈ ρ.cocycle1 ↔ ρ.coboundary1 f = 0 := by rfl

/-- Submodule of `3`-cocycles `Z³(L, V) = ker δ³₁ ⊓ ker δ³₂`. -/
def cocycle3 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Submodule R (Cochain3 R L V) :=
  LinearMap.ker ρ.coboundary3₁ ⊓ LinearMap.ker ρ.coboundary3₂

/-- Definitional unfolding of `Rep.cocycle3`. -/
theorem cocycle3_def {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    ρ.cocycle3 = LinearMap.ker ρ.coboundary3₁ ⊓ LinearMap.ker ρ.coboundary3₂ := by rfl

@[simp, grind =]
theorem mem_cocycle3_iff {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) {g : Cochain3 R L V} :
    g ∈ ρ.cocycle3 ↔ ρ.coboundary3₁ g = 0 ∧ ρ.coboundary3₂ g = 0 := by rfl

/-- Submodule of `3`-coboundaries `B³(L, V) = im δ¹` in `C³(L, V)`. -/
def coboundary3Range {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Submodule R (Cochain3 R L V) :=
  LinearMap.range ρ.coboundary1

/-- Definitional unfolding of `Rep.coboundary3Range`. -/
theorem coboundary3Range_def {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    ρ.coboundary3Range = LinearMap.range ρ.coboundary1 := by rfl

@[simp]
theorem mem_coboundary3Range_iff {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) {g : Cochain3 R L V} :
    g ∈ ρ.coboundary3Range ↔ ∃ f : Cochain1 R L V, ρ.coboundary1 f = g := by rfl

/-- Every `3`-coboundary is a `3`-cocycle: `B³(L, V) ≤ Z³(L, V)`. -/
theorem coboundary3Range_le_cocycle3 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    ρ.coboundary3Range ≤ ρ.cocycle3 := by
  rintro _ ⟨f, rfl⟩
  exact ⟨ρ.coboundary3₁_coboundary1 f, ρ.coboundary3₂_coboundary1 f⟩

/-- Submodule of `3`-coboundaries viewed inside `Z³(L, V)`. -/
def coboundary3Submodule {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Submodule R ρ.cocycle3 :=
  ρ.coboundary3Range.comap ρ.cocycle3.subtype

/-- Definitional unfolding of `Rep.coboundary3Submodule`. -/
theorem coboundary3Submodule_def {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    ρ.coboundary3Submodule = ρ.coboundary3Range.comap ρ.cocycle3.subtype := by rfl

@[simp]
theorem mem_coboundary3Submodule_iff {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) {g : ρ.cocycle3} :
    g ∈ ρ.coboundary3Submodule ↔ ∃ f : Cochain1 R L V, ρ.coboundary1 f = g.val := by rfl

/-- First cohomology `R`-module `H¹(L, V) = Z¹(L, V)`. -/
@[expose]
def Cohomology1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Type (max v w) :=
  ρ.cocycle1

/-- Additive group structure on `H¹(L, V)`. -/
instance instAddCommGroupCohomology1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    AddCommGroup ρ.Cohomology1 :=
  inferInstanceAs (AddCommGroup ρ.cocycle1)

/-- `R`-module structure on `H¹(L, V)`. -/
instance instModuleCohomology1 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    Module R ρ.Cohomology1 :=
  inferInstanceAs (Module R ρ.cocycle1)

/-- Canonical `R`-linear identification `H¹(L, V) ≃ₗ[R] Z¹(L, V)`. -/
def cohomology1Equiv {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : ρ.Cohomology1 ≃ₗ[R] ρ.cocycle1 :=
  LinearEquiv.refl R ρ.cocycle1

/-- Third cohomology `R`-module `H³(L, V) = Z³(L, V) / B³(L, V)`. -/
@[expose]
def Cohomology3 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : Type (max v w) :=
  ρ.cocycle3 ⧸ ρ.coboundary3Submodule

/-- Additive group structure on `H³(L, V)`. -/
instance instAddCommGroupCohomology3 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    AddCommGroup ρ.Cohomology3 :=
  Submodule.Quotient.addCommGroup ρ.coboundary3Submodule

/-- `R`-module structure on `H³(L, V)`. -/
instance instModuleCohomology3 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    Module R ρ.Cohomology3 :=
  Submodule.Quotient.module ρ.coboundary3Submodule

/-- Quotient projection `Z³(L, V) →ₗ[R] H³(L, V)` sending a `3`-cocycle to its cohomology
class. -/
def mkCohomology3 {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) : ρ.cocycle3 →ₗ[R] ρ.Cohomology3 :=
  Submodule.mkQ ρ.coboundary3Submodule

/-- A `3`-cocycle has trivial class in `H³(L, V)` if and only if it lies in `im δ¹`. -/
theorem mkCohomology3_eq_zero_iff {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (g : ρ.cocycle3) :
    ρ.mkCohomology3 g = 0 ↔ ∃ f : Cochain1 R L V, ρ.coboundary1 f = g.val := by
  change Submodule.Quotient.mk g = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two `3`-cocycles have the same class in `H³(L, V)` if and only if their difference lies in
`im δ¹`. -/
theorem mkCohomology3_eq_iff {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (g₁ g₂ : ρ.cocycle3) :
    ρ.mkCohomology3 g₁ = ρ.mkCohomology3 g₂ ↔
      ∃ f : Cochain1 R L V, ρ.coboundary1 f = g₁.val - g₂.val := by
  rw [← sub_eq_zero, ← map_sub, mkCohomology3_eq_zero_iff]
  rfl

/-- The quotient projection `Z³(L, V) →ₗ[R] H³(L, V)` is surjective. -/
theorem mkCohomology3_surjective {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) :
    Function.Surjective ρ.mkCohomology3 :=
  Submodule.mkQ_surjective ρ.coboundary3Submodule

/-- Descend a `3`-cocycle homomorphism vanishing on `B³(L, V)` to `H³(L, V)`. -/
def liftCohomology3 {M : Type*} [AddCommGroup M] [Module R M] {𝒯 : Algebra R L}
    (ρ : 𝒯.Rep V) (φ : ρ.cocycle3 →ₗ[R] M)
    (hφ : ρ.coboundary3Submodule ≤ LinearMap.ker φ) :
    ρ.Cohomology3 →ₗ[R] M :=
  Submodule.liftQ ρ.coboundary3Submodule φ hφ

@[simp]
theorem liftCohomology3_mkCohomology3 {M : Type*} [AddCommGroup M] [Module R M]
    {𝒯 : Algebra R L} (ρ : 𝒯.Rep V) (φ : ρ.cocycle3 →ₗ[R] M)
    (hφ : ρ.coboundary3Submodule ≤ LinearMap.ker φ) (g : ρ.cocycle3) :
    ρ.liftCohomology3 φ hφ (ρ.mkCohomology3 g) = φ g := by
  rfl

end Cohomology

section AdjointCohomology

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- A `1`-cocycle of the adjoint representation `Rep.adjoint 𝒯` is precisely a derivation of
`𝒯`. -/
theorem mem_cocycle1_adjoint_iff_isDerivation {𝒯 : Algebra R L} {f : L →ₗ[R] L} :
    f ∈ (Rep.adjoint 𝒯).cocycle1 ↔ 𝒯.IsDerivation f := by
  rw [mem_cocycle1_iff, isDerivation_iff]
  simp only [LinearMap.ext_iff, LinearMap.zero_apply, coboundary1_apply, Rep.adjoint_r,
    Rep.adjoint_m, Rep.adjoint_l, sub_eq_zero]
  exact forall₃_congr fun _ _ _ ↦ eq_comm

end AdjointCohomology

end Rep

end LeibnizTriple.Algebra
