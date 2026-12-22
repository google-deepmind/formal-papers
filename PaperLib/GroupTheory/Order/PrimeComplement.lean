module

public import PaperLib.GroupTheory.Order.Spectrum
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Prime Graph Complements, Section Monotonicity, and Mixed-Characteristic Semidirect Products

This module develops the complement $\overline{\Gamma}(M)$ (`Monoid.primeGraphCompl`) of the
Gruenberg–Kegel prime graph $\Gamma(M)$ (`Monoid.primeGraph`), its functoriality under
isomorphisms and group sections (subgroups and torsion quotients), isolation of prime vertices in
direct products, and element-order / prime-graph-complement characterizations for semidirect
products of mixed-characteristic $p$-groups acting coordinatewise.

## Main declarations

- `Monoid.primeGraphCompl`: the complement $\overline{\Gamma}(M) \coloneqq \Gamma(M)^c$ of the
  Gruenberg–Kegel prime graph on `Monoid.primeSpectrum M`, where distinct primes $p, q \in \pi(M)$
  are adjacent if and only if $p q \notin \omega(M)$.
- `MulEquiv.primeGraphComplIso`: canonical graph isomorphism
  $\overline{\Gamma}(M_1) \simeq_g \overline{\Gamma}(M_2)$ induced by a monoid isomorphism
  $M_1 \simeq_* M_2$.
- `Monoid.primeGraphCompl_adj_of_injective`, `Group.primeGraphCompl_adj_subgroup`,
  `Group.primeSpectrum_quotient_subset`, `Group.primeGraphCompl_adj_of_surjective`,
  `Group.primeGraphCompl_adj_quotient`, `Group.primeGraphCompl_adj_section`: section monotonicity
  showing that edges of $\overline{\Gamma}(G)$ restricted to the prime spectrum of any subgroup,
  torsion quotient, or finite section $H \cong K / N$ persist in $\overline{\Gamma}(H)$.
- `Monoid.primeGraphCompl_not_adj_prod_of_mem`,
  `Monoid.primeGraphCompl_prod_adj_iff_of_notMem_left`,
  `Monoid.primeGraphCompl_prod_isolated_of_primeSpectrum_subset`: direct-product non-adjacency of
  cross-factor primes, preservation of edges off the left spectrum, and isolation of vertices when
  $\pi(M_1) \subseteq \pi(M_2)$.
- `MulAut.piHom`: coordinatewise automorphism action $G \to_* \mathrm{Aut}(\prod_i V_i)$ induced
  by a family of actions $G \to_* \mathrm{Aut}(V_i)$.
- `Group.orderOf_mul_mem_orderSpectrum_semidirectProduct_iff`: single-factor mixed-order criterion
  for $r q \in \omega(N \rtimes_\varphi G)$ when $N$ is an abelian $r$-group and $q \neq r$ is
  prime, via fixed points of order-$q$ elements of $G$.
- `Group.primeSpectrum_semidirectProduct_pi`, `Group.primeGraphCompl_semidirectProduct_pi`,
  `Group.primeGraphCompl_semidirectProduct_pi_of_nonempty`: prime spectrum preservation and
  factor-by-factor characterization of adjacency in
  $\overline{\Gamma}\bigl((\prod_{r \in R} V_r) \rtimes G\bigr)$.
- `Group.mul_mem_orderSpectrum_semidirectProduct_prod_right_iff`,
  `Group.primeGraphCompl_semidirectProduct_prod_right`: independence of internal $\pi(H)$-edges in
  $\overline{\Gamma}\bigl((\prod_i V_i) \rtimes (H \times K)\bigr)$ from a coprime direct factor
  $K$ and from $p_i$-factors with $p_i \notin \pi(H)$.
- `primeGraphCompl_perm_fin_three_eq_top`, `primeGraphCompl_multiplicative_zmod_six_eq_bot`,
  `primeGraphCompl_prod_zmod_two_perm_fin_three_eq_bot`: concrete `[Nontrivial]` witnesses on
  $\mathrm{Sym}(3)$, $\mathbb{Z}/6\mathbb{Z}$, and
  $(\mathbb{Z}/2\mathbb{Z}) \times \mathrm{Sym}(3)$.
-/

@[expose] public section

/-! ### 1. Prime graph complement and isomorphism invariance -/

namespace Monoid

section ComplDefs

variable {M : Type*} [Monoid M]

variable (M) in
/-- The *prime graph complement* $\overline{\Gamma}(M)$ of a monoid $M$ is the graph complement
`(Monoid.primeGraph M)ᶜ` on `Monoid.primeSpectrum M`: distinct primes $p, q \in \pi(M)$ are
adjacent if and only if $p q \notin \omega(M)$. -/
def primeGraphCompl : SimpleGraph (primeSpectrum M) := (primeGraph M)ᶜ

variable (M) in
/-- Definitional expansion of `Monoid.primeGraphCompl`. -/
theorem primeGraphCompl_def : primeGraphCompl M = (primeGraph M)ᶜ := rfl

variable (M) in
/-- `Monoid.primeGraphCompl M` equals the graph complement `(Monoid.primeGraph M)ᶜ`. -/
theorem primeGraphCompl_eq_compl : primeGraphCompl M = (primeGraph M)ᶜ := rfl

variable (M) in
/-- Complementing `Monoid.primeGraphCompl M` recovers `Monoid.primeGraph M`. -/
@[simp]
theorem compl_primeGraphCompl : (primeGraphCompl M)ᶜ = primeGraph M :=
  compl_compl (primeGraph M)

/-- Adjacency in `Monoid.primeGraphCompl M`: two vertices $u, v \in \pi(M)$ are adjacent if and
only if $(u : \mathbb{N}) \neq (v : \mathbb{N})$ and
$(u : \mathbb{N}) \cdot (v : \mathbb{N}) \notin \omega(M)$. -/
@[simp, grind =]
theorem primeGraphCompl_adj_iff {u v : primeSpectrum M} :
    (primeGraphCompl M).Adj u v ↔ (u : ℕ) ≠ (v : ℕ) ∧ (u : ℕ) * (v : ℕ) ∉ orderSpectrum M := by
  simp only [primeGraphCompl, SimpleGraph.compl_adj, primeGraph_adj_iff, ne_eq, Subtype.ext_iff,
    not_and]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

end ComplDefs

end Monoid

namespace MulEquiv

section PrimeGraphComplIso

variable {M M₁ M₂ M₃ : Type*} [Monoid M] [Monoid M₁] [Monoid M₂] [Monoid M₃]

/-- A monoid isomorphism $e : M_1 \simeq_* M_2$ induces a canonical graph isomorphism
`e.primeGraphComplIso : Monoid.primeGraphCompl M₁ ≃g Monoid.primeGraphCompl M₂` between their
prime graph complements. -/
def primeGraphComplIso (e : M₁ ≃* M₂) :
    Monoid.primeGraphCompl M₁ ≃g Monoid.primeGraphCompl M₂ where
  toFun u := ⟨u.val, e.primeSpectrum_eq ▸ u.property⟩
  invFun v := ⟨v.val, e.primeSpectrum_eq.symm ▸ v.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {u v} ↦ by
    simp only [Equiv.coe_fn_mk, Monoid.primeGraphCompl_adj_iff, ne_eq, e.orderSpectrum_eq]

/-- Definitional expansion of `MulEquiv.primeGraphComplIso`. -/
theorem primeGraphComplIso_def (e : M₁ ≃* M₂) :
    e.primeGraphComplIso =
      { toFun := fun u ↦ ⟨u.val, e.primeSpectrum_eq ▸ u.property⟩
        invFun := fun v ↦ ⟨v.val, e.primeSpectrum_eq.symm ▸ v.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {u v} ↦ by
          simp only [Equiv.coe_fn_mk, Monoid.primeGraphCompl_adj_iff, ne_eq,
            e.orderSpectrum_eq] } :=
  rfl

/-- Forward evaluation of `MulEquiv.primeGraphComplIso` preserves the underlying prime number. -/
@[simp, grind =]
theorem primeGraphComplIso_apply (e : M₁ ≃* M₂) (u : Monoid.primeSpectrum M₁) :
    ((e.primeGraphComplIso u : Monoid.primeSpectrum M₂) : ℕ) = u := rfl

/-- Inverse evaluation of `MulEquiv.primeGraphComplIso` preserves the underlying prime number. -/
@[simp, grind =]
theorem primeGraphComplIso_symm_apply (e : M₁ ≃* M₂) (v : Monoid.primeSpectrum M₂) :
    ((e.primeGraphComplIso.symm v : Monoid.primeSpectrum M₁) : ℕ) = v := rfl

/-- The inverse of `e.primeGraphComplIso` is the isomorphism induced by `e.symm`. -/
@[simp]
theorem primeGraphComplIso_symm (e : M₁ ≃* M₂) :
    e.primeGraphComplIso.symm = e.symm.primeGraphComplIso := by ext v; rfl

variable (M) in
/-- The identity monoid isomorphism induces the identity isomorphism on
`Monoid.primeGraphCompl M`. -/
@[simp]
theorem primeGraphComplIso_refl :
    (MulEquiv.refl M).primeGraphComplIso = SimpleGraph.Iso.refl := by ext u; rfl

/-- `MulEquiv.primeGraphComplIso` respects composition of monoid isomorphisms. -/
theorem primeGraphComplIso_trans (e₁ : M₁ ≃* M₂) (e₂ : M₂ ≃* M₃) :
    (e₁.trans e₂).primeGraphComplIso = e₁.primeGraphComplIso.trans e₂.primeGraphComplIso := by
  ext u; rfl

end PrimeGraphComplIso

end MulEquiv

/-! ### 2. Section monotonicity (subgroups, torsion quotients, and finite sections) -/

namespace Monoid

section SectionMonoid

variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]

/-- Under an injective monoid homomorphism $f : M_1 \to_* M_2$, edges of
$\overline{\Gamma}(M_2)$ between primes in $\pi(M_1)$ persist in $\overline{\Gamma}(M_1)$. -/
theorem primeGraphCompl_adj_of_injective (f : M₁ →* M₂) (hf : Function.Injective f)
    {u v : primeSpectrum M₁}
    (hadj : (primeGraphCompl M₂).Adj
      ⟨u.val, primeSpectrum_subset_of_injective f hf u.property⟩
      ⟨v.val, primeSpectrum_subset_of_injective f hf v.property⟩) :
    (primeGraphCompl M₁).Adj u v := by
  rw [primeGraphCompl_adj_iff] at hadj ⊢
  exact ⟨hadj.1, fun hmem ↦ hadj.2 (orderSpectrum_subset_of_injective f hf hmem)⟩

/-- If $f : M_1 \to_* M_2$ is a surjective monoid homomorphism from a torsion monoid $M_1$
(every element has finite order), then $\omega(M_2) \subseteq \omega(M_1)$. -/
theorem orderSpectrum_subset_of_surjective (f : M₁ →* M₂) (hf : Function.Surjective f)
    (hfin : ∀ x : M₁, IsOfFinOrder x) :
    orderSpectrum M₂ ⊆ orderSpectrum M₁ := by
  rintro n ⟨y, _, rfl⟩
  obtain ⟨x, rfl⟩ := hf y
  exact mem_orderSpectrum_of_dvd (orderOf_mem_orderSpectrum (hfin x)) (orderOf_map_dvd f x)

/-- If $f : M_1 \to_* M_2$ is a surjective monoid homomorphism from a torsion monoid $M_1$, then
$\pi(M_2) \subseteq \pi(M_1)$. -/
theorem primeSpectrum_subset_of_surjective (f : M₁ →* M₂) (hf : Function.Surjective f)
    (hfin : ∀ x : M₁, IsOfFinOrder x) :
    primeSpectrum M₂ ⊆ primeSpectrum M₁ :=
  fun _ ⟨hn, hp⟩ ↦ ⟨orderSpectrum_subset_of_surjective f hf hfin hn, hp⟩

end SectionMonoid

end Monoid

namespace Group

section SectionGroup

/-- Edges of $\overline{\Gamma}(G)$ between primes of a subgroup $H \le G$ persist in
$\overline{\Gamma}(H)$. -/
theorem primeGraphCompl_adj_subgroup {G : Type*} [Group G] (H : Subgroup G)
    {u v : Monoid.primeSpectrum H}
    (hadj : (Monoid.primeGraphCompl G).Adj
      ⟨u.val, Monoid.primeSpectrum_subset_of_injective H.subtype H.subtype_injective u.property⟩
      ⟨v.val, Monoid.primeSpectrum_subset_of_injective H.subtype H.subtype_injective v.property⟩) :
    (Monoid.primeGraphCompl H).Adj u v :=
  Monoid.primeGraphCompl_adj_of_injective H.subtype H.subtype_injective hadj

/-- Under a surjective group homomorphism $f : G \to_* Q$ from a torsion group $G$, edges of
$\overline{\Gamma}(G)$ between primes in $\pi(Q)$ persist in $\overline{\Gamma}(Q)$. -/
theorem primeGraphCompl_adj_of_surjective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (hfin : ∀ g : G, IsOfFinOrder g)
    {u v : Monoid.primeSpectrum Q}
    (hadj : (Monoid.primeGraphCompl G).Adj
      ⟨u.val, Monoid.primeSpectrum_subset_of_surjective f hf hfin u.property⟩
      ⟨v.val, Monoid.primeSpectrum_subset_of_surjective f hf hfin v.property⟩) :
    (Monoid.primeGraphCompl Q).Adj u v := by
  rw [Monoid.primeGraphCompl_adj_iff] at hadj ⊢
  exact ⟨hadj.1, fun hmem ↦ hadj.2 (Monoid.orderSpectrum_subset_of_surjective f hf hfin hmem)⟩

/-- For a finite group $G$ and normal subgroup $N \trianglelefteq G$, the prime spectrum of the
quotient $G / N$ is contained in $\pi(G)$. -/
theorem primeSpectrum_quotient_subset {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Monoid.primeSpectrum (G ⧸ N) ⊆ Monoid.primeSpectrum G :=
  Monoid.primeSpectrum_subset_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) isOfFinOrder_of_finite

/-- For a finite group $G$ and normal subgroup $N \trianglelefteq G$, edges of
$\overline{\Gamma}(G)$ between primes of $G / N$ persist in $\overline{\Gamma}(G / N)$. -/
theorem primeGraphCompl_adj_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {u v : Monoid.primeSpectrum (G ⧸ N)}
    (hadj : (Monoid.primeGraphCompl G).Adj
      ⟨u.val, primeSpectrum_quotient_subset N u.property⟩
      ⟨v.val, primeSpectrum_quotient_subset N v.property⟩) :
    (Monoid.primeGraphCompl (G ⧸ N)).Adj u v :=
  primeGraphCompl_adj_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) isOfFinOrder_of_finite hadj

/-- Every finite section $H \simeq_* K / N$ of a group $G$ (with $K \le G$ finite and
$N \trianglelefteq K$) satisfies $\pi(H) \subseteq \pi(G)$. -/
theorem primeSpectrum_section_subset {G H : Type*} [Group G] [Group H]
    (K : Subgroup G) [Finite K] (N : Subgroup K) [N.Normal] (e : H ≃* K ⧸ N) :
    Monoid.primeSpectrum H ⊆ Monoid.primeSpectrum G := by
  intro p hp
  have hpQ : p ∈ Monoid.primeSpectrum (K ⧸ N) := e.primeSpectrum_eq ▸ hp
  exact Monoid.primeSpectrum_subset_of_injective K.subtype K.subtype_injective
    (primeSpectrum_quotient_subset N hpQ)

/-- Section monotonicity for prime graph complements: if $H \simeq_* K / N$ is a finite section
of $G$ ($K \le G$ finite, $N \trianglelefteq K$), then edges of $\overline{\Gamma}(G)$ between
vertices of $\pi(H)$ persist in $\overline{\Gamma}(H)$. -/
theorem primeGraphCompl_adj_section {G H : Type*} [Group G] [Group H]
    (K : Subgroup G) [Finite K] (N : Subgroup K) [N.Normal] (e : H ≃* K ⧸ N)
    {u v : Monoid.primeSpectrum H}
    (hadj : (Monoid.primeGraphCompl G).Adj
      ⟨u.val, primeSpectrum_section_subset K N e u.property⟩
      ⟨v.val, primeSpectrum_section_subset K N e v.property⟩) :
    (Monoid.primeGraphCompl H).Adj u v := by
  have hadjK : (Monoid.primeGraphCompl K).Adj
      ⟨u.val, primeSpectrum_quotient_subset N (e.primeSpectrum_eq ▸ u.property)⟩
      ⟨v.val, primeSpectrum_quotient_subset N (e.primeSpectrum_eq ▸ v.property)⟩ :=
    primeGraphCompl_adj_subgroup K hadj
  have hadjQ : (Monoid.primeGraphCompl (K ⧸ N)).Adj
      (e.primeGraphComplIso u) (e.primeGraphComplIso v) :=
    primeGraphCompl_adj_quotient N hadjK
  exact e.primeGraphComplIso.map_rel_iff.mp hadjQ

end SectionGroup

end Group

/-! ### 3. Direct products and central-factor isolation -/

namespace Monoid

section DirectProduct

variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]

/-- Cross-factor non-adjacency in $\overline{\Gamma}(M_1 \times M_2)$: no prime in $\pi(M_1)$ is
adjacent in $\overline{\Gamma}(M_1 \times M_2)$ to any prime in $\pi(M_2)$. -/
theorem primeGraphCompl_not_adj_prod_of_mem {u v : primeSpectrum (M₁ × M₂)}
    (hu : (u : ℕ) ∈ primeSpectrum M₁) (hv : (v : ℕ) ∈ primeSpectrum M₂) :
    ¬ (primeGraphCompl (M₁ × M₂)).Adj u v := by
  rw [primeGraphCompl_adj_iff]
  rintro ⟨hne, hnot⟩
  have hadj := primeGraph_prod_adj_of_ne hu hv hne
  rw [primeGraph_adj_iff] at hadj
  exact hnot hadj.2

/-- Adjacency in $\overline{\Gamma}(M_1 \times M_2)$ between two primes of $\pi(M_2)$ that do not
belong to $\pi(M_1)$ coincides with adjacency in $\overline{\Gamma}(M_2)$. -/
theorem primeGraphCompl_prod_adj_iff_of_notMem_left {u v : primeSpectrum M₂}
    (hu : (u : ℕ) ∉ primeSpectrum M₁) (hv : (v : ℕ) ∉ primeSpectrum M₁) :
    (primeGraphCompl (M₁ × M₂)).Adj
      ⟨u.val, primeSpectrum_subset_of_injective (MonoidHom.inr M₁ M₂)
        (Prod.mk_right_injective 1) u.property⟩
      ⟨v.val, primeSpectrum_subset_of_injective (MonoidHom.inr M₁ M₂)
        (Prod.mk_right_injective 1) v.property⟩ ↔
    (primeGraphCompl M₂).Adj u v := by
  constructor
  · exact primeGraphCompl_adj_of_injective (MonoidHom.inr M₁ M₂) (Prod.mk_right_injective 1)
  · intro hadj
    rw [primeGraphCompl_adj_iff] at hadj ⊢
    refine ⟨hadj.1, fun hmem ↦ hadj.2 ?_⟩
    rw [orderSpectrum_prod, Set.mem_image2] at hmem
    obtain ⟨a, ha, b, hb, hlcm⟩ := hmem
    have ha1 : a = 1 := by
      by_contra hne1
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hr_mem : r ∈ primeSpectrum M₁ :=
        ⟨mem_orderSpectrum_of_dvd ha hr_dvd, hr_prime⟩
      have hr_mul : r ∣ (u : ℕ) * (v : ℕ) :=
        hr_dvd.trans (hlcm ▸ Nat.dvd_lcm_left a b)
      rcases hr_prime.dvd_mul.mp hr_mul with hru | hrv
      · have hreq : r = (u : ℕ) :=
          ((Nat.dvd_prime u.property.2).mp hru).resolve_left hr_prime.ne_one
        exact hu (hreq ▸ hr_mem)
      · have hreq : r = (v : ℕ) :=
          ((Nat.dvd_prime v.property.2).mp hrv).resolve_left hr_prime.ne_one
        exact hv (hreq ▸ hr_mem)
    subst ha1
    rw [Nat.lcm_one_left] at hlcm
    exact hlcm ▸ hb

/-- Isolation of left-factor primes in $\overline{\Gamma}(M_1 \times M_2)$: if
$\pi(M_1) \subseteq \pi(M_2)$, then every vertex $u \in \pi(M_1)$ is isolated in
$\overline{\Gamma}(M_1 \times M_2)$. -/
theorem primeGraphCompl_prod_isolated_of_primeSpectrum_subset
    (hsub : primeSpectrum M₁ ⊆ primeSpectrum M₂)
    {u : primeSpectrum (M₁ × M₂)} (hu : (u : ℕ) ∈ primeSpectrum M₁)
    (v : primeSpectrum (M₁ × M₂)) :
    ¬ (primeGraphCompl (M₁ × M₂)).Adj u v := by
  have hv₂ : (v : ℕ) ∈ primeSpectrum M₂ := by
    have hv_mem : (v : ℕ) ∈ primeSpectrum M₁ ∪ primeSpectrum M₂ := by
      simpa [primeSpectrum_prod] using v.property
    rcases hv_mem with hv₁ | hv₂
    · exact hsub hv₁
    · exact hv₂
  exact primeGraphCompl_not_adj_prod_of_mem hu hv₂

end DirectProduct

end Monoid

/-! ### 4. Coordinatewise automorphism actions and mixed-characteristic semidirect products -/

namespace MulAut

section PiHom

variable {G ι : Type*} {V : ι → Type*} [Monoid G] [∀ i, Mul (V i)]

/-- Given a family of actions `φ i : G →* MulAut (V i)` on multiplicative types `V i`,
`MulAut.piHom φ` is the induced coordinatewise action `G →* MulAut (∀ i, V i)`. -/
def piHom (φ : ∀ i, G →* MulAut (V i)) : G →* MulAut (∀ i, V i) where
  toFun g := MulEquiv.piCongrRight fun i ↦ φ i g
  map_one' := by ext f i; simp
  map_mul' g₁ g₂ := by ext f i; simp

/-- Definitional expansion of `MulAut.piHom`. -/
theorem piHom_def (φ : ∀ i, G →* MulAut (V i)) (g : G) :
    piHom φ g = MulEquiv.piCongrRight fun i ↦ φ i g := rfl

/-- Forward coordinate evaluation of `MulAut.piHom`. -/
@[simp, grind =]
theorem piHom_apply (φ : ∀ i, G →* MulAut (V i)) (g : G) (f : ∀ i, V i) (i : ι) :
    piHom φ g f i = φ i g (f i) := rfl

/-- Inverse coordinate evaluation of `MulAut.piHom`. -/
@[simp, grind =]
theorem piHom_symm_apply (φ : ∀ i, G →* MulAut (V i)) (g : G) (f : ∀ i, V i) (i : ι) :
    (piHom φ g).symm f i = (φ i g).symm (f i) := rfl

end PiHom

end MulAut

namespace Group

section SemidirectMixedChar

private lemma orderOf_eq_prime_of_isPGroup_eq {G : Type*} [Group G] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hG : IsPGroup r G) {x : G} (hx : orderOf x = p) :
    p = r := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow x
  exact ((Nat.dvd_prime hr).mp (hp.dvd_of_dvd_pow (hx.symm.trans hk).dvd)).resolve_left hp.ne_one

private lemma exists_orderOf_eq_prime_of_isPGroup {G : Type*} [Group G] [Nontrivial G] {r : ℕ}
    (hr : r.Prime) (hG : IsPGroup r G) : ∃ x : G, orderOf x = r := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨v, hv⟩ := exists_ne (1 : G)
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow v
  exact ⟨v ^ (orderOf v / r),
    orderOf_pow_orderOf_div (hk.symm ▸ pow_pos hr.pos k).ne' (hG.dvd_orderOf hv)⟩

private lemma exists_coord_orderOf_eq_prime {ι : Type*} {V : ι → Type*} [∀ i, Group (V i)]
    {p : ℕ} (hp : p.Prime) {f : ∀ i, V i} (hf : orderOf f = p) :
    ∃ i : ι, orderOf (f i) = p := by
  have hf1 : f ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hf
    exact hp.ne_one hf.symm
  have ⟨i, hi⟩ : ∃ i : ι, f i ≠ 1 := by
    by_contra h
    push Not at h
    exact hf1 (funext h)
  have hdvd : orderOf (f i) ∣ p := hf ▸ orderOf_map_dvd (Pi.evalMonoidHom V i) f
  have hne1 : orderOf (f i) ≠ 1 := mt orderOf_eq_one_iff.mp hi
  exact ⟨i, ((Nat.dvd_prime hp).mp hdvd).resolve_left hne1⟩

private lemma orderOf_rightHom_eq_or_one {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} {p : ℕ} (hp : p.Prime) {x : N ⋊[φ] G} (hx : orderOf x = p) :
    orderOf (SemidirectProduct.rightHom x) = 1 ∨ orderOf (SemidirectProduct.rightHom x) = p :=
  (Nat.dvd_prime hp).mp (hx ▸ orderOf_map_dvd SemidirectProduct.rightHom x)

private lemma mul_mem_orderSpectrum_of_commute_primes {M : Type*} [Monoid M] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {a b : M}
    (ha : orderOf a = p) (hb : orderOf b = q) (hcomm : Commute a b) :
    p * q ∈ Monoid.orderSpectrum M := by
  have hcop : (orderOf a).Coprime (orderOf b) := by
    rw [ha, hb]
    exact (Nat.coprime_primes hp hq).mpr hne
  have hord : orderOf (a * b) = p * q := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ha, hb]
  exact ⟨a * b, orderOf_pos_iff.mp (hord.symm ▸ mul_pos hp.pos hq.pos), hord⟩

private lemma orderOf_left_of_right_eq_one {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} {x : N ⋊[φ] G} (hr : x.right = 1) :
    orderOf x.left = orderOf x := by
  have hinl : SemidirectProduct.inl x.left = x := SemidirectProduct.ext rfl hr.symm
  rw [← orderOf_injective (SemidirectProduct.inl (φ := φ))
    SemidirectProduct.inl_injective x.left, hinl]

private noncomputable def piSingleSemidirectMap {G ι : Type*} {V : ι → Type*}
    [Group G] [∀ i, Group (V i)] (φ : ∀ i, G →* MulAut (V i)) (i : ι) :
    V i ⋊[φ i] G →* (∀ j, V j) ⋊[MulAut.piHom φ] G :=
  let _ := Classical.decEq ι
  SemidirectProduct.map (MonoidHom.mulSingle V i) (MonoidHom.id G) fun g ↦ by
    ext v j
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.mulSingle_apply,
      MulAut.piHom_apply, MonoidHom.id_apply]
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.mulSingle_eq_of_ne hji]

private lemma piSingleSemidirectMap_injective {G ι : Type*} {V : ι → Type*}
    [Group G] [∀ i, Group (V i)] (φ : ∀ i, G →* MulAut (V i)) (i : ι) :
    Function.Injective (piSingleSemidirectMap φ i) := by
  classical
  intro x y hxy
  have hl : (piSingleSemidirectMap φ i x).left = (piSingleSemidirectMap φ i y).left :=
    congrArg SemidirectProduct.left hxy
  have hr : (piSingleSemidirectMap φ i x).right = (piSingleSemidirectMap φ i y).right :=
    congrArg SemidirectProduct.right hxy
  simp only [piSingleSemidirectMap, SemidirectProduct.map_left, SemidirectProduct.map_right,
    MonoidHom.id_apply] at hl hr
  exact SemidirectProduct.ext (Pi.mulSingle_injective i hl) hr

private def piEvalSemidirectMap {G ι : Type*} {V : ι → Type*} [Group G] [∀ i, Group (V i)]
    (φ : ∀ i, G →* MulAut (V i)) (i : ι) :
    (∀ j, V j) ⋊[MulAut.piHom φ] G →* V i ⋊[φ i] G :=
  SemidirectProduct.map (Pi.evalMonoidHom V i) (MonoidHom.id G) fun _ ↦ rfl

private lemma orderOf_pow_right_of_mul {M : Type*} [Monoid M] {x : M} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hord : orderOf x = p * q) :
    orderOf (x ^ q) = p := by
  have hpos : orderOf x ≠ 0 := by rw [hord]; exact (mul_pos hp hq).ne'
  have hdiv : q = orderOf x / p := by rw [hord, Nat.mul_div_cancel_left q hp]
  rw [hdiv]
  exact orderOf_pow_orderOf_div hpos (hord ▸ dvd_mul_right p q)

private lemma exists_factor_mul_mem_of_right_one {G : Type*} [Group G] {R : Set ℕ}
    {V : R → Type*} [∀ r : R, Group (V r)] (φ : ∀ r : R, G →* MulAut (V r))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {a b : (∀ r : R, V r) ⋊[MulAut.piHom φ] G}
    (ha_ord : orderOf a = p) (hb_ord : orderOf b = q) (hcomm : Commute a b)
    (ha1 : orderOf (SemidirectProduct.rightHom a) = 1)
    (hbq : orderOf (SemidirectProduct.rightHom b) = q) :
    ∃ r : R, p * q ∈ Monoid.orderSpectrum (V r ⋊[φ r] G) := by
  have har1 : a.right = 1 := orderOf_eq_one_iff.mp ha1
  obtain ⟨r, hr_ord⟩ :=
    exists_coord_orderOf_eq_prime hp ((orderOf_left_of_right_eq_one har1).trans ha_ord)
  refine ⟨r, ?_⟩
  let π := piEvalSemidirectMap φ r
  have hπa : orderOf (π a) = p := by
    have hπa_eq : π a = SemidirectProduct.inl (a.left r) := SemidirectProduct.ext rfl har1
    rw [hπa_eq, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective, hr_ord]
  have hπb : orderOf (π b) = q :=
    Nat.dvd_antisymm (hb_ord ▸ orderOf_map_dvd π b)
      (hbq ▸ orderOf_map_dvd SemidirectProduct.rightHom (π b))
  exact mul_mem_orderSpectrum_of_commute_primes hp hq hne hπa hπb (hcomm.map π)

/-- Single-factor mixed-order characterization for a semidirect product $N \rtimes_\varphi G$
with $N$ an abelian $r$-group ($r$ prime) and $q \neq r$ prime:
$r q \in \omega(N \rtimes_\varphi G)$ if and only if either $r q \in \omega(G)$ or some element
$g \in G$ of order $q$ fixes a nontrivial element $v \in N$. -/
theorem orderOf_mul_mem_orderSpectrum_semidirectProduct_iff
    {G N : Type*} [Group G] [CommGroup N] {r q : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hrq : r ≠ q) (hN : IsPGroup r N) (φ : G →* MulAut N) :
    r * q ∈ Monoid.orderSpectrum (N ⋊[φ] G) ↔
      r * q ∈ Monoid.orderSpectrum G ∨
        ∃ (v : N) (g : G), v ≠ 1 ∧ orderOf g = q ∧ φ g v = v := by
  have : Fact r.Prime := ⟨hr⟩
  constructor
  · rintro ⟨x, _, hord⟩
    let a : N ⋊[φ] G := x ^ q
    let b : N ⋊[φ] G := x ^ r
    have ha_ord : orderOf a = r := orderOf_pow_right_of_mul hr.pos hq.pos hord
    have hb_ord : orderOf b = q :=
      orderOf_pow_right_of_mul hq.pos hr.pos (mul_comm r q ▸ hord)
    have hcomm : Commute a b := Commute.pow_pow_self x q r
    have hgb_ord : orderOf (SemidirectProduct.rightHom b) = q := by
      rcases orderOf_rightHom_eq_or_one hq hb_ord with h1 | hq'
      · exfalso
        have hbl : orderOf b.left = q :=
          (orderOf_left_of_right_eq_one (orderOf_eq_one_iff.mp h1)).trans hb_ord
        exact hrq.symm (orderOf_eq_prime_of_isPGroup_eq hq hr hN hbl)
      · exact hq'
    rcases orderOf_rightHom_eq_or_one hr ha_ord with ha1 | har
    · right
      have har1 : a.right = 1 := orderOf_eq_one_iff.mp ha1
      refine ⟨a.left, b.right, ?_, hgb_ord, ?_⟩
      · intro hv1
        have ha_eq1 : a = 1 := SemidirectProduct.ext hv1 har1
        rw [ha_eq1, orderOf_one] at ha_ord
        exact hr.ne_one ha_ord.symm
      · have hleft : (a * b).left = (b * a).left := congrArg SemidirectProduct.left hcomm.eq
        simp only [SemidirectProduct.mul_left, har1, map_one, MulAut.one_apply] at hleft
        rw [mul_comm a.left b.left] at hleft
        exact (mul_left_cancel hleft).symm
    · left
      exact mul_mem_orderSpectrum_of_commute_primes hr hq hrq har hgb_ord
        (hcomm.map SemidirectProduct.rightHom)
  · rintro (hG | ⟨v, g, hv, hg, hfix⟩)
    · exact Monoid.orderSpectrum_subset_of_injective SemidirectProduct.inr
        SemidirectProduct.inr_injective hG
    · have hv_pos : 0 < orderOf v := by
        obtain ⟨k, hk⟩ := hN.exists_orderOf_eq_pow v
        exact hk.symm ▸ pow_pos hr.pos k
      let w : N := v ^ (orderOf v / r)
      have hw_ord : orderOf w = r := orderOf_pow_orderOf_div hv_pos.ne' (hN.dvd_orderOf hv)
      have hw_fix : φ g w = w := by
        change φ g (v ^ (orderOf v / r)) = v ^ (orderOf v / r)
        rw [map_pow, hfix]
      have ha : orderOf (SemidirectProduct.inl w : N ⋊[φ] G) = r := by
        rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective, hw_ord]
      have hb : orderOf (SemidirectProduct.inr g : N ⋊[φ] G) = q := by
        rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective, hg]
      have hcomm : Commute (SemidirectProduct.inl w : N ⋊[φ] G)
          (SemidirectProduct.inr g : N ⋊[φ] G) := by
        rw [Commute, SemiconjBy]
        ext <;> simp [hw_fix]
      exact mul_mem_orderSpectrum_of_commute_primes hr hq hrq ha hb hcomm

/-- Adding a normal $r$-group $N$ with $r \in \pi(G)$ in a semidirect product $N \rtimes_\varphi G$
does not enlarge the prime spectrum: $\pi(N \rtimes_\varphi G) = \pi(G)$. -/
theorem primeSpectrum_semidirectProduct_of_isPGroup {G N : Type*} [Group G] [Group N] {r : ℕ}
    (hr : r ∈ Monoid.primeSpectrum G) (hN : IsPGroup r N) (φ : G →* MulAut N) :
    Monoid.primeSpectrum (N ⋊[φ] G) = Monoid.primeSpectrum G := by
  refine Set.Subset.antisymm ?_
    (Monoid.primeSpectrum_subset_of_injective SemidirectProduct.inr SemidirectProduct.inr_injective)
  rintro p ⟨⟨x, _, hx_ord⟩, hp⟩
  rcases orderOf_rightHom_eq_or_one hp hx_ord with h1 | hp'
  · have hxl : orderOf x.left = p :=
      (orderOf_left_of_right_eq_one (orderOf_eq_one_iff.mp h1)).trans hx_ord
    exact (orderOf_eq_prime_of_isPGroup_eq hp hr.2 hN hxl) ▸ hr
  · exact ⟨⟨SemidirectProduct.rightHom x, orderOf_pos_iff.mp (hp'.symm ▸ hp.pos), hp'⟩, hp⟩

/-- Prime spectrum preservation for a coordinatewise semidirect product by a family of $r$-groups
indexed by $R \subseteq \pi(G)$: $\pi\bigl((\prod_{r \in R} V_r) \rtimes G\bigr) = \pi(G)$. -/
theorem primeSpectrum_semidirectProduct_pi {G : Type*} [Group G] {R : Set ℕ}
    (hR : R ⊆ Monoid.primeSpectrum G) {V : R → Type*} [∀ r : R, Group (V r)]
    (hV : ∀ r : R, IsPGroup r.val (V r)) (φ : ∀ r : R, G →* MulAut (V r)) :
    Monoid.primeSpectrum ((∀ r : R, V r) ⋊[MulAut.piHom φ] G) = Monoid.primeSpectrum G := by
  refine Set.Subset.antisymm ?_
    (Monoid.primeSpectrum_subset_of_injective SemidirectProduct.inr SemidirectProduct.inr_injective)
  rintro p ⟨⟨x, _, hx_ord⟩, hp⟩
  rcases orderOf_rightHom_eq_or_one hp hx_ord with h1 | hp'
  · have hxl : orderOf x.left = p :=
      (orderOf_left_of_right_eq_one (orderOf_eq_one_iff.mp h1)).trans hx_ord
    obtain ⟨r, hr_ord⟩ := exists_coord_orderOf_eq_prime hp hxl
    exact (orderOf_eq_prime_of_isPGroup_eq hp (hR r.property).2 (hV r) hr_ord) ▸ hR r.property
  · exact ⟨⟨SemidirectProduct.rightHom x, orderOf_pos_iff.mp (hp'.symm ▸ hp.pos), hp'⟩, hp⟩

/-- Exact characterization of mixed prime products $p q$ in the order spectrum of
$(\prod_{r \in R} V_r) \rtimes G$ when each $V_r$ is a nontrivial $r$-group for
$r \in R \subseteq \pi(G)$: $p q \in \omega\bigl((\prod_{r \in R} V_r) \rtimes G\bigr)$ holds if
and only if $p q \in \omega(G)$, both $p$ and $q$ lie in $R$, or
$p q \in \omega(V_r \rtimes_{\varphi_r} G)$ for some $r \in R$. -/
theorem mul_mem_orderSpectrum_semidirectProduct_pi_iff {G : Type*} [Group G] {R : Set ℕ}
    (hR : R ⊆ Monoid.primeSpectrum G) {V : R → Type*} [∀ r : R, Group (V r)]
    [∀ r : R, Nontrivial (V r)] (hV : ∀ r : R, IsPGroup r.val (V r))
    (φ : ∀ r : R, G →* MulAut (V r)) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p * q ∈ Monoid.orderSpectrum ((∀ r : R, V r) ⋊[MulAut.piHom φ] G) ↔
      p * q ∈ Monoid.orderSpectrum G ∨
        (p ∈ R ∧ q ∈ R) ∨
        ∃ r : R, p * q ∈ Monoid.orderSpectrum (V r ⋊[φ r] G) := by
  classical
  constructor
  · rintro ⟨x, _, hord⟩
    let a : (∀ r : R, V r) ⋊[MulAut.piHom φ] G := x ^ q
    let b : (∀ r : R, V r) ⋊[MulAut.piHom φ] G := x ^ p
    have ha_ord : orderOf a = p := orderOf_pow_right_of_mul hp.pos hq.pos hord
    have hb_ord : orderOf b = q :=
      orderOf_pow_right_of_mul hq.pos hp.pos (mul_comm p q ▸ hord)
    have hcomm : Commute a b := Commute.pow_pow_self x q p
    rcases orderOf_rightHom_eq_or_one hp ha_ord with ha1 | hap <;>
      rcases orderOf_rightHom_eq_or_one hq hb_ord with hb1 | hbq
    · right; left
      obtain ⟨r₁, hr₁⟩ := exists_coord_orderOf_eq_prime hp
        ((orderOf_left_of_right_eq_one (orderOf_eq_one_iff.mp ha1)).trans ha_ord)
      obtain ⟨r₂, hr₂⟩ := exists_coord_orderOf_eq_prime hq
        ((orderOf_left_of_right_eq_one (orderOf_eq_one_iff.mp hb1)).trans hb_ord)
      exact ⟨(orderOf_eq_prime_of_isPGroup_eq hp (hR r₁.property).2 (hV r₁) hr₁) ▸ r₁.property,
        (orderOf_eq_prime_of_isPGroup_eq hq (hR r₂.property).2 (hV r₂) hr₂) ▸ r₂.property⟩
    · exact Or.inr (Or.inr
        (exists_factor_mul_mem_of_right_one φ hp hq hne ha_ord hb_ord hcomm ha1 hbq))
    · obtain ⟨r, hr⟩ :=
        exists_factor_mul_mem_of_right_one φ hq hp hne.symm hb_ord ha_ord hcomm.symm hb1 hap
      exact Or.inr (Or.inr ⟨r, mul_comm q p ▸ hr⟩)
    · exact Or.inl (mul_mem_orderSpectrum_of_commute_primes hp hq hne hap hbq
        (hcomm.map SemidirectProduct.rightHom))
  · rintro (hG | ⟨hpR, hqR⟩ | ⟨r, hr⟩)
    · exact Monoid.orderSpectrum_subset_of_injective SemidirectProduct.inr
        SemidirectProduct.inr_injective hG
    · let rp : R := ⟨p, hpR⟩
      let rq : R := ⟨q, hqR⟩
      have hrne : rp ≠ rq := fun h ↦ hne (congrArg Subtype.val h)
      obtain ⟨vp, hvp⟩ := exists_orderOf_eq_prime_of_isPGroup hp (hV rp)
      obtain ⟨vq, hvq⟩ := exists_orderOf_eq_prime_of_isPGroup hq (hV rq)
      let fp : ∀ r : R, V r := MonoidHom.mulSingle V rp vp
      let fq : ∀ r : R, V r := MonoidHom.mulSingle V rq vq
      have hfp : orderOf fp = p := by
        rw [orderOf_injective (MonoidHom.mulSingle V rp) (Pi.mulSingle_injective rp), hvp]
      have hfq : orderOf fq = q := by
        rw [orderOf_injective (MonoidHom.mulSingle V rq) (Pi.mulSingle_injective rq), hvq]
      have hcomm : Commute fp fq := by
        rw [Commute, SemiconjBy]
        ext s
        simp only [Pi.mul_apply, fp, fq, MonoidHom.mulSingle_apply]
        by_cases hsp : s = rp
        · subst hsp
          simp [Pi.mulSingle_eq_of_ne hrne]
        · simp [Pi.mulSingle_eq_of_ne hsp]
      exact Monoid.orderSpectrum_subset_of_injective SemidirectProduct.inl
        SemidirectProduct.inl_injective
        (mul_mem_orderSpectrum_of_commute_primes hp hq hne hfp hfq hcomm)
    · exact Monoid.orderSpectrum_subset_of_injective (piSingleSemidirectMap φ r)
        (piSingleSemidirectMap_injective φ r) hr

/-- Adjacency in the prime graph complement of $(\prod_{r \in R} V_r) \rtimes G$ for arbitrary
$R \subseteq \pi(G)$ and nontrivial $r$-groups $V_r$: two primes $u, v \in \pi(G)$ are adjacent in
$\overline{\Gamma}\bigl((\prod_{r \in R} V_r) \rtimes G\bigr)$ if and only if they are adjacent in
$\overline{\Gamma}(G)$, not both in $R$, and adjacent in
$\overline{\Gamma}(V_r \rtimes_{\varphi_r} G)$ for every $r \in R$. -/
theorem primeGraphCompl_semidirectProduct_pi {G : Type*} [Group G] {R : Set ℕ}
    (hR : R ⊆ Monoid.primeSpectrum G) {V : R → Type*} [∀ r : R, Group (V r)]
    [∀ r : R, Nontrivial (V r)] (hV : ∀ r : R, IsPGroup r.val (V r))
    (φ : ∀ r : R, G →* MulAut (V r)) (u v : Monoid.primeSpectrum G) :
    (Monoid.primeGraphCompl ((∀ r : R, V r) ⋊[MulAut.piHom φ] G)).Adj
      ⟨u.val, (primeSpectrum_semidirectProduct_pi hR hV φ).symm ▸ u.property⟩
      ⟨v.val, (primeSpectrum_semidirectProduct_pi hR hV φ).symm ▸ v.property⟩ ↔
    (Monoid.primeGraphCompl G).Adj u v ∧
      ¬ ((u : ℕ) ∈ R ∧ (v : ℕ) ∈ R) ∧
      ∀ r : R, (Monoid.primeGraphCompl (V r ⋊[φ r] G)).Adj
        ⟨u.val, (primeSpectrum_semidirectProduct_of_isPGroup (hR r.property) (hV r)
            (φ r)).symm ▸ u.property⟩
        ⟨v.val, (primeSpectrum_semidirectProduct_of_isPGroup (hR r.property) (hV r)
            (φ r)).symm ▸ v.property⟩ := by
  simp only [Monoid.primeGraphCompl_adj_iff]
  constructor
  · rintro ⟨hne, hnot⟩
    rw [mul_mem_orderSpectrum_semidirectProduct_pi_iff
      hR hV φ u.property.2 v.property.2 hne] at hnot
    push Not at hnot
    exact ⟨⟨hne, hnot.1⟩, fun ⟨huR, hvR⟩ ↦ hnot.2.1 huR hvR, fun r ↦ ⟨hne, hnot.2.2 r⟩⟩
  · rintro ⟨⟨hne, hG⟩, hnotR, hall⟩
    refine ⟨hne, ?_⟩
    rw [mul_mem_orderSpectrum_semidirectProduct_pi_iff hR hV φ u.property.2 v.property.2 hne]
    rintro (h | h | ⟨r, hr⟩)
    · exact hG h
    · exact hnotR h
    · exact (hall r).2 hr

/-- When $R \subseteq \pi(G)$ is nonempty, adjacency in $\overline{\Gamma}(G)$ is implied by the
single-factor conditions, so adjacency in
$\overline{\Gamma}\bigl((\prod_{r \in R} V_r) \rtimes G\bigr)$ reduces to
$\neg(u \in R \wedge v \in R)$ and adjacency in $\overline{\Gamma}(V_r \rtimes_{\varphi_r} G)$
for all $r \in R$. -/
theorem primeGraphCompl_semidirectProduct_pi_of_nonempty {G : Type*} [Group G] {R : Set ℕ}
    (hR : R ⊆ Monoid.primeSpectrum G) (hRne : R.Nonempty) {V : R → Type*} [∀ r : R, Group (V r)]
    [∀ r : R, Nontrivial (V r)] (hV : ∀ r : R, IsPGroup r.val (V r))
    (φ : ∀ r : R, G →* MulAut (V r)) (u v : Monoid.primeSpectrum G) :
    (Monoid.primeGraphCompl ((∀ r : R, V r) ⋊[MulAut.piHom φ] G)).Adj
      ⟨u.val, (primeSpectrum_semidirectProduct_pi hR hV φ).symm ▸ u.property⟩
      ⟨v.val, (primeSpectrum_semidirectProduct_pi hR hV φ).symm ▸ v.property⟩ ↔
    ¬ ((u : ℕ) ∈ R ∧ (v : ℕ) ∈ R) ∧
      ∀ r : R, (Monoid.primeGraphCompl (V r ⋊[φ r] G)).Adj
        ⟨u.val, (primeSpectrum_semidirectProduct_of_isPGroup (hR r.property) (hV r)
            (φ r)).symm ▸ u.property⟩
        ⟨v.val, (primeSpectrum_semidirectProduct_of_isPGroup (hR r.property) (hV r)
            (φ r)).symm ▸ v.property⟩ := by
  rw [primeGraphCompl_semidirectProduct_pi hR hV φ u v]
  refine ⟨fun ⟨_, hnotR, hall⟩ ↦ ⟨hnotR, hall⟩, fun ⟨hnotR, hall⟩ ↦ ⟨?_, hnotR, hall⟩⟩
  obtain ⟨r₀, hr₀⟩ := hRne
  exact Monoid.primeGraphCompl_adj_of_injective SemidirectProduct.inr
    SemidirectProduct.inr_injective (hall ⟨r₀, hr₀⟩)

end SemidirectMixedChar

/-! ### 5. Independence of internal edges from a coprime direct factor -/

section SemidirectProdRight

private def restrictToPrimeSpectrum {ι : Type*} {p : ι → ℕ} {V : ι → Type*}
    [∀ i, Group (V i)] (S : Set ℕ) :
    (∀ i, V i) →* ∀ i : {i : ι // p i ∈ S}, V i.val where
  toFun f i := f i.val
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def extendFromPrimeSpectrum {ι : Type*} {p : ι → ℕ} {V : ι → Type*}
    [∀ i, Group (V i)] (S : Set ℕ) :
    (∀ i : {i : ι // p i ∈ S}, V i.val) →* ∀ i, V i where
  toFun f i :=
    let _ := Classical.propDecidable (p i ∈ S)
    if h : p i ∈ S then f ⟨i, h⟩ else 1
  map_one' := by classical ext i; simp
  map_mul' f g := by classical ext i; by_cases h : p i ∈ S <;> simp [h]

private lemma extendFromPrimeSpectrum_injective {ι : Type*} {p : ι → ℕ} {V : ι → Type*}
    [∀ i, Group (V i)] (S : Set ℕ) :
    Function.Injective (extendFromPrimeSpectrum (p := p) (V := V) S) := by
  classical
  intro f g hfg
  ext ⟨i, hi⟩
  simpa [extendFromPrimeSpectrum, hi] using congrFun hfg i

private lemma mem_of_prime_dvd_mul {S : Set ℕ} {r u v : ℕ}
    (hr : r.Prime) (hu : u ∈ S) (hup : u.Prime) (hv : v ∈ S) (hvp : v.Prime)
    (hdvd : r ∣ u * v) : r ∈ S := by
  rcases hr.dvd_mul.mp hdvd with hru | hrv
  · exact ((Nat.dvd_prime hup).mp hru).resolve_left hr.ne_one ▸ hu
  · exact ((Nat.dvd_prime hvp).mp hrv).resolve_left hr.ne_one ▸ hv

/-- Independence of prime-product orders in $\pi(H)$ from a coprime direct factor $K$ and from
$p_i$-factors with $p_i \notin \pi(H)$: if $\pi(H) \cap \pi(K) = \emptyset$, $V_i$ is a
$p_i$-group for each $i \in \iota$ ($p_i$ prime), and $H \times K$ acts coordinatewise on
$B = \prod_{i \in \iota} V_i$, then for any primes $u, v \in \pi(H)$,
$u v \in \omega\bigl(B \rtimes (H \times K)\bigr)$ if and only if
$u v \in \omega(B_H \rtimes H)$, where $B_H = \prod_{p_i \in \pi(H)} V_i$. -/
theorem mul_mem_orderSpectrum_semidirectProduct_prod_right_iff
    {H K ι : Type*} [Group H] [Group K]
    (hHK : Disjoint (Monoid.primeSpectrum H) (Monoid.primeSpectrum K))
    {p : ι → ℕ} (hp : ∀ i, (p i).Prime) {V : ι → Type*} [∀ i, Group (V i)]
    (hV : ∀ i, IsPGroup (p i) (V i)) (φ : ∀ i, (H × K) →* MulAut (V i))
    {u v : ℕ} (hu : u ∈ Monoid.primeSpectrum H) (hv : v ∈ Monoid.primeSpectrum H) :
    u * v ∈ Monoid.orderSpectrum ((∀ i, V i) ⋊[MulAut.piHom φ] (H × K)) ↔
      u * v ∈ Monoid.orderSpectrum
        ((∀ i : {i : ι // p i ∈ Monoid.primeSpectrum H}, V i.val) ⋊[MulAut.piHom fun i ↦
          (φ i.val).comp (MonoidHom.inl H K)] H) := by
  classical
  let φB : (H × K) →* MulAut (∀ i, V i) := MulAut.piHom φ
  let φBH : H →* MulAut (∀ i : {i : ι // p i ∈ Monoid.primeSpectrum H}, V i.val) :=
    MulAut.piHom fun i ↦ (φ i.val).comp (MonoidHom.inl H K)
  constructor
  · rintro ⟨x, _, hord⟩
    have huv_pos : 0 < u * v := mul_pos hu.2.pos hv.2.pos
    let projK : ((∀ i, V i) ⋊[φB] (H × K)) →* K :=
      (MonoidHom.snd H K).comp SemidirectProduct.rightHom
    have hkx : x.right.2 = 1 := by
      by_contra hk1
      have hkdvd : orderOf (projK x) ∣ u * v := hord ▸ orderOf_map_dvd projK x
      have hkpos : 0 < orderOf (projK x) := Nat.pos_of_dvd_of_pos hkdvd huv_pos
      obtain ⟨r, hr_prime, hr_dvd⟩ :=
        Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hk1)
      have hrK : r ∈ Monoid.primeSpectrum K :=
        ⟨Monoid.mem_orderSpectrum_of_dvd
          (Monoid.orderOf_mem_orderSpectrum (orderOf_pos_iff.mp hkpos)) hr_dvd, hr_prime⟩
      exact Set.disjoint_left.mp hHK
        (mem_of_prime_dvd_mul hr_prime hu hu.2 hv hv.2 (hr_dvd.trans hkdvd)) hrK
    let φB_H : H →* MulAut (∀ i, V i) := φB.comp (MonoidHom.inl H K)
    let embH : ((∀ i, V i) ⋊[φB_H] H) →* ((∀ i, V i) ⋊[φB] (H × K)) :=
      SemidirectProduct.map (MonoidHom.id _) (MonoidHom.inl H K) fun _ ↦ rfl
    have hembH_inj : Function.Injective embH := fun a b hab ↦ by
      have hl : (embH a).left = (embH b).left := congrArg SemidirectProduct.left hab
      have hr : (embH a).right = (embH b).right := congrArg SemidirectProduct.right hab
      exact SemidirectProduct.ext hl (Prod.mk_left_injective 1 hr)
    let y : (∀ i, V i) ⋊[φB_H] H := ⟨x.left, x.right.1⟩
    have hy_ord : orderOf y = u * v := by
      have hy_emb : embH y = x := SemidirectProduct.ext rfl (Prod.ext rfl hkx.symm)
      rw [← orderOf_injective embH hembH_inj y, hy_emb, hord]
    let projBH : ((∀ i, V i) ⋊[φB_H] H) →*
        ((∀ i : {i : ι // p i ∈ Monoid.primeSpectrum H}, V i.val) ⋊[φBH] H) :=
      SemidirectProduct.map (restrictToPrimeSpectrum (p := p) (Monoid.primeSpectrum H))
        (MonoidHom.id H) fun _ ↦ by ext f i; rfl
    let z := projBH y
    have hz_dvd : orderOf z ∣ u * v := hy_ord ▸ orderOf_map_dvd projBH y
    have hz_eq : orderOf z = u * v := by
      by_contra hz_ne
      have hm_pos : 0 < orderOf z := Nat.pos_of_dvd_of_pos hz_dvd huv_pos
      have hym_ord : orderOf (y ^ orderOf z) = (u * v) / orderOf z := by
        rw [orderOf_pow' y hm_pos.ne', hy_ord, Nat.gcd_eq_right hz_dvd]
      have hym_ne1 : orderOf (y ^ orderOf z) ≠ 1 := fun h1 ↦ by
        have heq := Nat.mul_div_cancel' hz_dvd
        rw [hym_ord] at h1; rw [h1, mul_one] at heq; exact hz_ne heq
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hym_ne1
      have hrH : r ∈ Monoid.primeSpectrum H := mem_of_prime_dvd_mul hr_prime hu hu.2 hv hv.2
        (hr_dvd.trans (hym_ord ▸ Nat.div_dvd_of_dvd hz_dvd))
      have hproj_ym : projBH (y ^ orderOf z) = 1 := by rw [map_pow, pow_orderOf_eq_one]
      have hym_left_ord : orderOf (y ^ orderOf z).left = orderOf (y ^ orderOf z) :=
        orderOf_left_of_right_eq_one (congrArg SemidirectProduct.right hproj_ym)
      have hym_pos : 0 < orderOf (y ^ orderOf z).left := by
        rw [hym_left_ord, hym_ord]
        exact Nat.div_pos (Nat.le_of_dvd huv_pos hz_dvd) hm_pos
      let w : ∀ i, V i := (y ^ orderOf z).left ^ (orderOf (y ^ orderOf z).left / r)
      have hw_ord : orderOf w = r :=
        orderOf_pow_orderOf_div hym_pos.ne' (hym_left_ord.symm ▸ hr_dvd)
      obtain ⟨i, hi_ord⟩ := exists_coord_orderOf_eq_prime hr_prime hw_ord
      have hpiH : p i ∈ Monoid.primeSpectrum H :=
        (orderOf_eq_prime_of_isPGroup_eq hr_prime (hp i) (hV i) hi_ord) ▸ hrH
      have hcoord1 : (y ^ orderOf z).left i = 1 :=
        congrFun (congrArg SemidirectProduct.left hproj_ym) ⟨i, hpiH⟩
      have hwi1 : w i = 1 := by
        change ((y ^ orderOf z).left ^ (orderOf (y ^ orderOf z).left / r)) i = 1
        rw [Pi.pow_apply, hcoord1, one_pow]
      rw [hwi1, orderOf_one] at hi_ord
      exact hr_prime.ne_one hi_ord.symm
    exact ⟨z, orderOf_pos_iff.mp (hz_eq.symm ▸ huv_pos), hz_eq⟩
  · intro hBH
    let emb : ((∀ i : {i : ι // p i ∈ Monoid.primeSpectrum H}, V i.val) ⋊[φBH] H) →*
        ((∀ i, V i) ⋊[φB] (H × K)) :=
      SemidirectProduct.map
        (extendFromPrimeSpectrum (p := p) (V := V) (Monoid.primeSpectrum H))
        (MonoidHom.inl H K) fun h ↦ by
          ext f i
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, extendFromPrimeSpectrum,
            MonoidHom.coe_mk, OneHom.coe_mk, φB, φBH, MulAut.piHom_apply]
          by_cases hi : p i ∈ Monoid.primeSpectrum H <;> simp [hi]
    have hemb_inj : Function.Injective emb := fun a b hab ↦ by
      have hl : (emb a).left = (emb b).left := congrArg SemidirectProduct.left hab
      have hr : (emb a).right = (emb b).right := congrArg SemidirectProduct.right hab
      exact SemidirectProduct.ext
        (extendFromPrimeSpectrum_injective (p := p) (V := V) (Monoid.primeSpectrum H) hl)
        (Prod.mk_left_injective 1 hr)
    exact Monoid.orderSpectrum_subset_of_injective emb hemb_inj hBH

/-- Adjacency in $\overline{\Gamma}\bigl((\prod_i V_i) \rtimes (H \times K)\bigr)$ between
internal primes $u, v \in \pi(H)$ is unaffected by a coprime direct factor $K$
($\pi(H) \cap \pi(K) = \emptyset$) and by $p_i$-factors with $p_i \notin \pi(H)$. -/
theorem primeGraphCompl_semidirectProduct_prod_right
    {H K ι : Type*} [Group H] [Group K]
    (hHK : Disjoint (Monoid.primeSpectrum H) (Monoid.primeSpectrum K))
    {p : ι → ℕ} (hp : ∀ i, (p i).Prime) {V : ι → Type*} [∀ i, Group (V i)]
    (hV : ∀ i, IsPGroup (p i) (V i)) (φ : ∀ i, (H × K) →* MulAut (V i))
    (u v : Monoid.primeSpectrum H) :
    (Monoid.primeGraphCompl ((∀ i, V i) ⋊[MulAut.piHom φ] (H × K))).Adj
      ⟨u.val, Monoid.primeSpectrum_subset_of_injective
        (SemidirectProduct.inr.comp (MonoidHom.inl H K))
        (SemidirectProduct.inr_injective.comp (Prod.mk_left_injective 1)) u.property⟩
      ⟨v.val, Monoid.primeSpectrum_subset_of_injective
        (SemidirectProduct.inr.comp (MonoidHom.inl H K))
        (SemidirectProduct.inr_injective.comp (Prod.mk_left_injective 1)) v.property⟩ ↔
    (Monoid.primeGraphCompl
      ((∀ i : {i : ι // p i ∈ Monoid.primeSpectrum H}, V i.val) ⋊[MulAut.piHom fun i ↦
        (φ i.val).comp (MonoidHom.inl H K)] H)).Adj
      ⟨u.val, Monoid.primeSpectrum_subset_of_injective SemidirectProduct.inr
        SemidirectProduct.inr_injective u.property⟩
      ⟨v.val, Monoid.primeSpectrum_subset_of_injective SemidirectProduct.inr
        SemidirectProduct.inr_injective v.property⟩ := by
  simp only [Monoid.primeGraphCompl_adj_iff]
  refine ⟨fun ⟨hne, hnot⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hnot⟩ ↦ ⟨hne, ?_⟩⟩
  · rwa [← mul_mem_orderSpectrum_semidirectProduct_prod_right_iff hHK hp hV φ u.property v.property]
  · rwa [mul_mem_orderSpectrum_semidirectProduct_prod_right_iff hHK hp hV φ u.property v.property]

end SemidirectProdRight

end Group

/-! ### 6. Concrete `[Nontrivial]` separation and direct-product isolation witnesses -/

section Witnesses

/-- The prime graph complement of $\mathrm{Sym}(3)$ is complete (`⊤`). -/
theorem primeGraphCompl_perm_fin_three_eq_top :
    Monoid.primeGraphCompl (Equiv.Perm (Fin 3)) = ⊤ := by
  rw [Monoid.primeGraphCompl_eq_compl, primeGraph_perm_fin_three_eq_bot, compl_bot]

/-- The distinct primes $2$ and $3$ are adjacent in $\overline{\Gamma}(\mathrm{Sym}(3))$. -/
theorem primeGraphCompl_perm_fin_three_adj_two_three :
    (Monoid.primeGraphCompl (Equiv.Perm (Fin 3))).Adj
      ⟨2, by rw [primeSpectrum_perm_fin_three]; simp⟩
      ⟨3, by rw [primeSpectrum_perm_fin_three]; simp⟩ := by
  rw [Monoid.primeGraphCompl_adj_iff]
  exact ⟨by decide, six_notMem_orderSpectrum_perm_fin_three⟩

/-- The prime graph complement of $\mathrm{Sym}(3)$ has at least one edge (`≠ ⊥`). -/
theorem primeGraphCompl_perm_fin_three_ne_bot :
    Monoid.primeGraphCompl (Equiv.Perm (Fin 3)) ≠ ⊥ := fun hbot ↦ by
  have hadj := primeGraphCompl_perm_fin_three_adj_two_three
  rw [hbot] at hadj; exact hadj

/-- The prime graph complement of $\mathbb{Z}/6\mathbb{Z}$ is edgeless (`⊥`). -/
theorem primeGraphCompl_multiplicative_zmod_six_eq_bot :
    Monoid.primeGraphCompl (Multiplicative (ZMod 6)) = ⊥ := by
  rw [Monoid.primeGraphCompl_eq_compl, primeGraph_multiplicative_zmod_six_eq_top, compl_top]

/-- The primes $2$ and $3$ are not adjacent in $\overline{\Gamma}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem primeGraphCompl_multiplicative_zmod_six_not_adj_two_three :
    ¬ (Monoid.primeGraphCompl (Multiplicative (ZMod 6))).Adj
      ⟨2, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩
      ⟨3, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩ := by
  rw [primeGraphCompl_multiplicative_zmod_six_eq_bot]; exact id

/-- The prime graph complement of $\mathbb{Z}/6\mathbb{Z}$ is not complete (`≠ ⊤`), separating it
from $\overline{\Gamma}(\mathrm{Sym}(3))$. -/
theorem primeGraphCompl_multiplicative_zmod_six_ne_top :
    Monoid.primeGraphCompl (Multiplicative (ZMod 6)) ≠ ⊤ := fun htop ↦ by
  have hnot := primeGraphCompl_multiplicative_zmod_six_not_adj_two_three
  rw [htop] at hnot; exact hnot (by simp)

/-- Direct-product isolation witness: taking the direct product of $\mathbb{Z}/2\mathbb{Z}$ with
$\mathrm{Sym}(3)$ satisfies $\pi(\mathbb{Z}/2\mathbb{Z}) = \{2\} \subseteq \{2, 3\} =
\pi(\mathrm{Sym}(3))$, isolating the vertex $2$ and destroying the $2$–$3$ edge of
$\overline{\Gamma}(\mathrm{Sym}(3))$, so
$\overline{\Gamma}((\mathbb{Z}/2\mathbb{Z}) \times \mathrm{Sym}(3)) = \bot$. -/
theorem primeGraphCompl_prod_zmod_two_perm_fin_three_eq_bot :
    Monoid.primeGraphCompl (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) = ⊥ := by
  have hpi2 : Monoid.primeSpectrum (Multiplicative (ZMod 2)) = {2} := by
    have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    ext p
    rw [Group.mem_primeSpectrum_iff_dvd_natCard, hcard, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, hdvd⟩ ↦ ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one,
      by rintro rfl; exact ⟨Nat.prime_two, dvd_rfl⟩⟩
  have hsub : Monoid.primeSpectrum (Multiplicative (ZMod 2)) ⊆
      Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
    rw [hpi2, primeSpectrum_perm_fin_three]; intro p hp; simp_all
  have hpi_prod :
      Monoid.primeSpectrum (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) = {2, 3} := by
    rw [Monoid.primeSpectrum_prod, hpi2, primeSpectrum_perm_fin_three]; ext p; simp
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  have hu : (u : ℕ) = 2 ∨ (u : ℕ) = 3 := by simpa [hpi_prod] using u.property
  have hv : (v : ℕ) = 2 ∨ (v : ℕ) = 3 := by simpa [hpi_prod] using v.property
  rcases hu with hu2 | hu3
  · exact Monoid.primeGraphCompl_prod_isolated_of_primeSpectrum_subset hsub
      (by rw [hpi2, Set.mem_singleton_iff]; exact hu2) v
  · rcases hv with hv2 | hv3
    · exact fun hadj ↦ Monoid.primeGraphCompl_prod_isolated_of_primeSpectrum_subset hsub
        (by rw [hpi2, Set.mem_singleton_iff]; exact hv2) u hadj.symm
    · intro hadj
      rw [Monoid.primeGraphCompl_adj_iff] at hadj
      exact hadj.1 (hu3.trans hv3.symm)

end Witnesses
