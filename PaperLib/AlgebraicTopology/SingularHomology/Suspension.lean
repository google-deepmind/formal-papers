module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced

/-!
# Unreduced Topological Suspensions and the Mayer--Vietoris Suspension Isomorphism

The unreduced suspension $\Sigma X$ of a topological space $X$ is the quotient space obtained from
$\{N, S\} \amalg (I \times X)$ by identifying $(0, x) \sim N$ and $(1, x) \sim S$ for all $x \in X$.
Covering $\Sigma X$ by the open pole complements $U_+ = \Sigma X \setminus \{S\}$ and
$U_- = \Sigma X \setminus \{N\}$ decomposes $\Sigma X$ into two contractible open subspaces whose
intersection $U_+ \cap U_-$ is homeomorphic to $(0, 1) \times X$ and homotopy equivalent to $X$
(unconditionally, including $X = \emptyset$). Feeding this cover into the reduced Mayer--Vietoris
connecting morphism yields natural suspension isomorphisms
$\widetilde{H}_{n+1}(\Sigma X; R) \xrightarrow{\sim} \widetilde{H}_n(X; R)$ and iterated suspension
isomorphisms $\widetilde{H}_{n+k}(\Sigma^k X; R) \xrightarrow{\sim} \widetilde{H}_n(X; R)$ for all
$n, k \in \mathbb{N}$.

## Main declarations

- `TauCeti.TopologicalSuspension`: the unreduced suspension $\Sigma X$, with north pole
  `TauCeti.TopologicalSuspension.north`, south pole `TauCeti.TopologicalSuspension.south`, meridian
  map `TauCeti.TopologicalSuspension.mkSusp`, universal property
  `TauCeti.TopologicalSuspension.lift`, functorial map `TauCeti.TopologicalSuspension.map`, pole
  reflection `TauCeti.TopologicalSuspension.symmHomeomorph`, and path-connectedness instance
  `TauCeti.TopologicalSuspension.pathConnectedSpace` when `[Nonempty X]`.
- `ContinuousMap.Homotopy.suspension`, `ContinuousMap.HomotopyEquiv.suspension`: functoriality of
  $\Sigma$ on homotopies and homotopy equivalences.
- `TauCeti.TopologicalSuspension.upperCap`, `TauCeti.TopologicalSuspension.lowerCap`,
  `TauCeti.TopologicalSuspension.mapsTo_map_upperCap`,
  `TauCeti.TopologicalSuspension.mapsTo_map_lowerCap`,
  `TauCeti.TopologicalSuspension.contractibleSpace_upperCap`,
  `TauCeti.TopologicalSuspension.contractibleSpace_lowerCap`,
  `TauCeti.TopologicalSuspension.capInterHomeomorph`,
  `TauCeti.TopologicalSuspension.capInterHomeomorph_map`,
  `TauCeti.openIntervalProdHomotopyEquiv`,
  `TauCeti.TopologicalSuspension.openIntervalProdHomotopyEquiv_comp_capInterHomeomorph_map`:
  contractibility of $U_+$ and $U_-$, functoriality of the cap cover, the natural equatorial band
  homeomorphism $(U_+ \cap U_-) \simeq_{\mathrm{t}} (0, 1) \times X$, and the projection homotopy
  equivalence $(0, 1) \times X \simeq_{\mathrm{h}} X$.
- `TauCeti.isZero_reducedSingularHomology_zero_topologicalSuspension`,
  `TauCeti.topologicalSuspensionReducedHomologyIso`,
  `TauCeti.topologicalSuspensionReducedHomologyIso_hom_naturality`: vanishing of
  $\widetilde{H}_0(\Sigma X; R)$ for nonempty $X$, the natural Mayer--Vietoris suspension
  isomorphism $\widetilde{H}_{n+1}(\Sigma X; R) \cong \widetilde{H}_n(X; R)$, and its naturality in
  continuous maps $f \colon X \to Y$.
- `TauCeti.TopologicalSuspension.iter`, `TauCeti.TopologicalSuspension.iterMap`,
  `TauCeti.iteratedTopologicalSuspensionReducedHomologyIso`,
  `TauCeti.iteratedTopologicalSuspensionReducedHomologyIso_hom_naturality`: iterated suspension
  $\Sigma^k X$ and the natural iterated isomorphism
  $\widetilde{H}_{n+k}(\Sigma^k X; R) \cong \widetilde{H}_n(X; R)$ for all $n, k \in \mathbb{N}$.

## References

* Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
  continua*, arXiv:2403.15595 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v w u' v'

namespace TauCeti

open Set Topology unitInterval

section TopologicalSuspension

private def suspNormalize (X : Type u) (a : Bool ⊕ (I × X)) : Bool ⊕ (I × X) := by
  classical
  exact match a with
  | .inl b => .inl b
  | .inr p =>
    if p.1 = 0 then .inl false
    else if p.1 = 1 then .inl true
    else .inr p

/-- The **unreduced suspension** $\Sigma X$ of a space $X$, obtained from
$\{N, S\} \amalg (I \times X)$ by identifying $(0, x) \sim N$ and $(1, x) \sim S$ for all
$x \in X$. -/
def TopologicalSuspension (X : Type u) : Type u :=
  Quotient (Setoid.ker (suspNormalize X))

namespace TopologicalSuspension

section ExplicitX

variable (X : Type u)

/-- The north pole $N \in \Sigma X$. -/
def north : TopologicalSuspension X := Quotient.mk _ (.inl false)

/-- The south pole $S \in \Sigma X$. -/
def south : TopologicalSuspension X := Quotient.mk _ (.inl true)

/-- Every unreduced suspension $\Sigma X$ is nonempty, witnessed by its north pole $N$. -/
instance instNonempty : Nonempty (TopologicalSuspension X) := ⟨north X⟩

variable [TopologicalSpace X]

/-- Quotient topology on the unreduced suspension $\Sigma X$. -/
@[no_expose] instance instTopologicalSpace : TopologicalSpace (TopologicalSuspension X) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (suspNormalize X))))

/-- The suspension meridian map $\sigma_X \colon I \times X \to \Sigma X$. -/
def mkSusp : C(I × X, TopologicalSuspension X) :=
  ⟨fun p ↦ Quotient.mk _ (.inr p), continuous_quot_mk.comp continuous_inr⟩

end ExplicitX

section Underlying

variable {X : Type u}

private lemma north_eq_south_iff' :
    north X = south X ↔ suspNormalize X (.inl false) = suspNormalize X (.inl true) :=
  Quotient.eq (r := Setoid.ker (suspNormalize X))

/-- The north pole `north X` is distinct from the south pole `south X`. -/
@[simp] lemma north_ne_south : north X ≠ south X := by
  intro h; rw [north_eq_south_iff'] at h; simp [suspNormalize] at h

/-- The south pole `south X` is distinct from the north pole `north X`. -/
@[simp] lemma south_ne_north : south X ≠ north X := north_ne_south.symm

/-- Every unreduced suspension $\Sigma X$ has distinct north and south poles. -/
instance instNontrivial : Nontrivial (TopologicalSuspension X) :=
  ⟨⟨north X, south X, north_ne_south⟩⟩

end Underlying

variable {X : Type u} [TopologicalSpace X]

private lemma mkSusp_eq_north_iff' {p : I × X} :
    mkSusp X p = north X ↔ suspNormalize X (.inr p) = suspNormalize X (.inl false) :=
  Quotient.eq (r := Setoid.ker (suspNormalize X))

private lemma mkSusp_eq_south_iff' {p : I × X} :
    mkSusp X p = south X ↔ suspNormalize X (.inr p) = suspNormalize X (.inl true) :=
  Quotient.eq (r := Setoid.ker (suspNormalize X))

private lemma mkSusp_eq_mkSusp_iff' {p q : I × X} :
    mkSusp X p = mkSusp X q ↔ suspNormalize X (.inr p) = suspNormalize X (.inr q) :=
  Quotient.eq (r := Setoid.ker (suspNormalize X))

/-- At height `0`, the meridian point `(0, x)` collapses to `north X`. -/
@[simp, grind =] lemma mkSusp_zero (x : X) : mkSusp X (0, x) = north X :=
  mkSusp_eq_north_iff'.2 (by simp [suspNormalize])

/-- At height `1`, the meridian point `(1, x)` collapses to `south X`. -/
@[simp, grind =] lemma mkSusp_one (x : X) : mkSusp X (1, x) = south X :=
  mkSusp_eq_south_iff'.2 (by simp [suspNormalize, one_ne_zero])

/-- A meridian point `mkSusp X (t, x)` equals `north X` iff `t = 0`. -/
@[simp, grind =]
lemma mkSusp_eq_north_iff {t : I} {x : X} :
    mkSusp X (t, x) = north X ↔ t = 0 := by
  rw [mkSusp_eq_north_iff']
  simp only [suspNormalize]
  split_ifs with h0 h1 <;> simp_all

/-- The north pole `north X` equals `mkSusp X (t, x)` iff `t = 0`. -/
@[simp, grind =] lemma north_eq_mkSusp_iff {t : I} {x : X} :
    north X = mkSusp X (t, x) ↔ t = 0 := by rw [eq_comm, mkSusp_eq_north_iff]

/-- A meridian point `mkSusp X (t, x)` equals `south X` iff `t = 1`. -/
@[simp, grind =]
lemma mkSusp_eq_south_iff {t : I} {x : X} :
    mkSusp X (t, x) = south X ↔ t = 1 := by
  rw [mkSusp_eq_south_iff']
  simp only [suspNormalize]
  split_ifs with h0 h1 <;> simp_all [zero_ne_one]

/-- The south pole `south X` equals `mkSusp X (t, x)` iff `t = 1`. -/
@[simp, grind =] lemma south_eq_mkSusp_iff {t : I} {x : X} :
    south X = mkSusp X (t, x) ↔ t = 1 := by rw [eq_comm, mkSusp_eq_south_iff]

/-- Equality criterion for two meridian points `mkSusp X (s, x)` and `mkSusp X (t, y)`. -/
@[simp, grind =]
lemma mkSusp_eq_mkSusp_iff {s t : I} {x y : X} :
    mkSusp X (s, x) = mkSusp X (t, y) ↔
      (s = t ∧ x = y) ∨ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  rw [mkSusp_eq_mkSusp_iff']
  simp only [suspNormalize]
  split_ifs with hs0 hs1 ht0 ht1 <;> simp_all [Prod.ext_iff, eq_comm, zero_ne_one]

/-- Induction principle for points of $\Sigma X$. -/
@[elab_as_elim]
lemma ind {p : TopologicalSuspension X → Prop} (hnorth : p (north X)) (hsouth : p (south X))
    (hmerid : ∀ q : I × X, p (mkSusp X q)) (z : TopologicalSuspension X) : p z := by
  induction z using Quotient.ind with
  | _ a =>
    rcases a with b | q
    · cases b <;> assumption
    · exact hmerid q

/-- The suspension $\Sigma X$ is the quotient of $\mathrm{Bool} \oplus (I \times X)$. -/
theorem isQuotientMap_sumElim :
    IsQuotientMap (Sum.elim (fun b : Bool ↦ bif b then south X else north X) (⇑(mkSusp X))) := by
  have h : Sum.elim (fun b : Bool ↦ bif b then south X else north X) (⇑(mkSusp X)) =
      Quotient.mk (Setoid.ker (suspNormalize X)) := by
    funext a; rcases a with b | q
    · cases b <;> rfl
    · rfl
  rw [h]
  exact isQuotientMap_quot_mk

/-- Openness criterion on $\Sigma X$ via preimage under $\sigma_X$. -/
theorem isOpen_iff_preimage {S : Set (TopologicalSuspension X)} :
    IsOpen S ↔ IsOpen (mkSusp X ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isOpen_preimage, isOpen_sum_iff]
  exact ⟨And.right, fun h ↦ ⟨isOpen_discrete _, h⟩⟩

/-- Closedness criterion on $\Sigma X$ via preimage under $\sigma_X$. -/
theorem isClosed_iff_preimage {S : Set (TopologicalSuspension X)} :
    IsClosed S ↔ IsClosed (mkSusp X ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isClosed_preimage, isClosed_sum_iff]
  exact ⟨And.right, fun h ↦ ⟨isClosed_discrete _, h⟩⟩

/-- Continuity criterion for maps out of $Z \times \Sigma X$ when $Z$ is locally compact. -/
theorem continuous_prod_iff {Z W : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    [TopologicalSpace W] {g : Z × TopologicalSuspension X → W} :
    Continuous g ↔
      (Continuous fun z : Z ↦ g (z, north X)) ∧
      (Continuous fun z : Z ↦ g (z, south X)) ∧
      (Continuous fun q : Z × (I × X) ↦ g (q.1, mkSusp X q.2)) := by
  refine ⟨fun hg ↦ ⟨hg.comp (by fun_prop), hg.comp (by fun_prop), hg.comp (by fun_prop)⟩,
    fun ⟨hn, hs, hm⟩ ↦ isQuotientMap_sumElim.continuous_lift_prod_right ?_⟩
  rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  refine ⟨?_, hm⟩
  rw [continuous_prod_of_discrete_right]
  rintro (_ | _)
  · exact hn
  · exact hs

/-- The north pole singleton $\{N\}$ is closed in $\Sigma X$. -/
theorem isClosed_singleton_north : IsClosed ({north X} : Set (TopologicalSuspension X)) := by
  rw [isClosed_iff_preimage]
  have hpre : mkSusp X ⁻¹' ({north X} : Set (TopologicalSuspension X)) =
      Prod.fst ⁻¹' {(0 : I)} := by ext ⟨t, x⟩; simp
  exact hpre ▸ isClosed_singleton.preimage continuous_fst

/-- The south pole singleton $\{S\}$ is closed in $\Sigma X$. -/
theorem isClosed_singleton_south : IsClosed ({south X} : Set (TopologicalSuspension X)) := by
  rw [isClosed_iff_preimage]
  have hpre : mkSusp X ⁻¹' ({south X} : Set (TopologicalSuspension X)) =
      Prod.fst ⁻¹' {(1 : I)} := by ext ⟨t, x⟩; simp
  exact hpre ▸ isClosed_singleton.preimage continuous_fst

section Lift

variable {W : Type w} [TopologicalSpace W] {wN wS : W} {g : C(I × X, W)}

private lemma sumElim_suspNormalize (hgN : ∀ x, g (0, x) = wN) (hgS : ∀ x, g (1, x) = wS)
    (a : Bool ⊕ (I × X)) :
    Sum.elim (fun b : Bool ↦ bif b then wS else wN) (⇑g) (suspNormalize X a) =
      Sum.elim (fun b : Bool ↦ bif b then wS else wN) (⇑g) a := by
  rcases a with b | p
  · rfl
  · simp only [suspNormalize]
    split_ifs with h0 h1
    · simp [← hgN p.2, ← h0]
    · simp [← hgS p.2, ← h1]
    · rfl

/-- Universal property of the unreduced suspension $\Sigma X$. -/
def lift (wN wS : W) (g : C(I × X, W))
    (hgN : ∀ x, g (0, x) = wN) (hgS : ∀ x, g (1, x) = wS) :
    C(TopologicalSuspension X, W) :=
  ⟨Quotient.lift (Sum.elim (fun b : Bool ↦ bif b then wS else wN) (⇑g)) fun a b hab ↦ by
      rw [← sumElim_suspNormalize hgN hgS a, ← sumElim_suspNormalize hgN hgS b, hab],
    Continuous.quotient_lift (continuous_bot.sumElim g.continuous) _⟩

/-- Evaluating `TopologicalSuspension.lift` at `north X` returns `wN`. -/
@[simp, grind =] lemma lift_north (hgN : ∀ x, g (0, x) = wN) (hgS : ∀ x, g (1, x) = wS) :
    lift wN wS g hgN hgS (north X) = wN := (rfl)

/-- Evaluating `TopologicalSuspension.lift` at `south X` returns `wS`. -/
@[simp, grind =] lemma lift_south (hgN : ∀ x, g (0, x) = wN) (hgS : ∀ x, g (1, x) = wS) :
    lift wN wS g hgN hgS (south X) = wS := (rfl)

/-- Evaluating `TopologicalSuspension.lift` at `mkSusp X p` returns `g p`. -/
@[simp, grind =] lemma lift_mkSusp (hgN : ∀ x, g (0, x) = wN) (hgS : ∀ x, g (1, x) = wS)
    (p : I × X) : lift wN wS g hgN hgS (mkSusp X p) = g p := (rfl)

/-- Extensionality for continuous maps out of $\Sigma X$. -/
@[ext]
theorem hom_ext {F G : C(TopologicalSuspension X, W)}
    (hnorth : F (north X) = G (north X)) (hsouth : F (south X) = G (south X))
    (hmerid : ∀ p : I × X, F (mkSusp X p) = G (mkSusp X p)) : F = G := by
  refine ContinuousMap.ext fun z ↦ ?_
  induction z using ind with
  | hnorth => exact hnorth
  | hsouth => exact hsouth
  | hmerid p => exact hmerid p

/-- Uniqueness in the universal property of $\Sigma X$. -/
theorem lift_unique (hgN : ∀ x, g (0, x) = wN) (hgS : ∀ x, g (1, x) = wS)
    {F : C(TopologicalSuspension X, W)} (hnorth : F (north X) = wN)
    (hsouth : F (south X) = wS) (hmerid : ∀ p : I × X, F (mkSusp X p) = g p) :
    F = lift wN wS g hgN hgS :=
  hom_ext (hnorth.trans (lift_north hgN hgS).symm)
    (hsouth.trans (lift_south hgN hgS).symm)
    (fun p ↦ (hmerid p).trans (lift_mkSusp hgN hgS p).symm)

end Lift

/-- Functorial action $\Sigma f \colon \Sigma X \to \Sigma Y$ of a continuous map
$f \colon X \to Y$. -/
def map {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    C(TopologicalSuspension X, TopologicalSuspension Y) :=
  lift (north Y) (south Y) ((mkSusp Y).comp ((ContinuousMap.id I).prodMap f))
    (fun x ↦ by simp) (fun x ↦ by simp)

/-- Definitional expansion of `TopologicalSuspension.map`. -/
lemma map_def {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    map f = lift (north Y) (south Y) ((mkSusp Y).comp ((ContinuousMap.id I).prodMap f))
      (fun x ↦ by simp) (fun x ↦ by simp) := (rfl)

/-- `TopologicalSuspension.map f` sends `north X` to `north Y`. -/
@[simp, grind =] lemma map_north {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    map f (north X) = north Y := (rfl)

/-- `TopologicalSuspension.map f` sends `south X` to `south Y`. -/
@[simp, grind =] lemma map_south {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    map f (south X) = south Y := (rfl)

/-- `TopologicalSuspension.map f` acts on a meridian point `mkSusp X p` by `(p.1, f p.2)`. -/
@[simp, grind =] lemma map_mkSusp {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) (p : I × X) :
    map f (mkSusp X p) = mkSusp Y (p.1, f p.2) := (rfl)

/-- `TopologicalSuspension.map` sends the identity map on `X` to the identity on
`TopologicalSuspension X`. -/
@[simp]
lemma map_id : map (ContinuousMap.id X) = ContinuousMap.id (TopologicalSuspension X) :=
  hom_ext (map_north _) (map_south _) (fun p ↦ by rw [map_mkSusp]; rfl)

/-- Functorial composition law for `TopologicalSuspension.map`. -/
@[simp]
lemma map_comp {Y : Type v} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    (TopologicalSuspension.map g).comp (TopologicalSuspension.map f) =
      TopologicalSuspension.map (g.comp f) :=
  hom_ext (by rw [ContinuousMap.comp_apply, map_north, map_north, map_north])
    (by rw [ContinuousMap.comp_apply, map_south, map_south, map_south])
    (fun p ↦ by rw [ContinuousMap.comp_apply, map_mkSusp, map_mkSusp, map_mkSusp]; rfl)

/-- Whenever $X$ is nonempty, $\Sigma X$ is path-connected. -/
instance pathConnectedSpace [Nonempty X] : PathConnectedSpace (TopologicalSuspension X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hjoin : ∀ z : TopologicalSuspension X, Joined (north X) z := by
    intro z
    induction z using ind with
    | hnorth => exact Joined.refl _
    | hsouth =>
      exact ⟨{
        toFun := fun s ↦ mkSusp X (s, x₀)
        continuous_toFun := (mkSusp X).continuous.comp (continuous_id.prodMk continuous_const)
        source' := mkSusp_zero x₀
        target' := mkSusp_one x₀ }⟩
    | hmerid q =>
      exact ⟨{
        toFun := fun s ↦ mkSusp X (Icc.convexComb 0 q.1 s, q.2)
        continuous_toFun := (mkSusp X).continuous.comp
          ((Icc.continuous_convexComb 0 q.1).prodMk continuous_const)
        source' := by simp
        target' := by simp }⟩
  exact ⟨⟨north X⟩, fun y z ↦ (hjoin y).symm.trans (hjoin z)⟩

section PoleReflection

variable (X)

private def symmMap : C(TopologicalSuspension X, TopologicalSuspension X) :=
  lift (south X) (north X)
    ⟨fun p ↦ mkSusp X (σ p.1, p.2),
      (mkSusp X).continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    (fun x ↦ by simp)
    (fun x ↦ by simp)

private lemma symmMap_involutive (z : TopologicalSuspension X) :
    symmMap X (symmMap X z) = z := by
  induction z using ind <;> simp [symmMap]

/-- Pole-swapping reflection homeomorphism $\Sigma X \simeq_{\mathrm{t}} \Sigma X$ exchanging
$N \leftrightarrow S$ and reflecting the interval parameter $t \mapsto 1 - t$. -/
def symmHomeomorph : TopologicalSuspension X ≃ₜ TopologicalSuspension X where
  toFun := symmMap X
  invFun := symmMap X
  left_inv := symmMap_involutive X
  right_inv := symmMap_involutive X
  continuous_toFun := (symmMap X).continuous
  continuous_invFun := (symmMap X).continuous

/-- The pole reflection `symmHomeomorph X` sends `north X` to `south X`. -/
@[simp, grind =] lemma symmHomeomorph_north : symmHomeomorph X (north X) = south X := (rfl)

/-- The pole reflection `symmHomeomorph X` sends `south X` to `north X`. -/
@[simp, grind =] lemma symmHomeomorph_south : symmHomeomorph X (south X) = north X := (rfl)

/-- The pole reflection `symmHomeomorph X` acts on a meridian point `mkSusp X p` by reversing the
interval coordinate. -/
@[simp, grind =] lemma symmHomeomorph_mkSusp (p : I × X) :
    symmHomeomorph X (mkSusp X p) = mkSusp X (σ p.1, p.2) := (rfl)

/-- The pole reflection `symmHomeomorph X` is its own inverse. -/
@[simp] lemma symmHomeomorph_symm : (symmHomeomorph X).symm = symmHomeomorph X :=
  Homeomorph.ext fun _ ↦ rfl

end PoleReflection

section OpenCover

section CapSets

variable (Y : Type u)

/-- The open upper cap $U_+ = \Sigma Y \setminus \{S\}$ complementing the south pole. -/
def upperCap : Set (TopologicalSuspension Y) := ({south Y}ᶜ : Set (TopologicalSuspension Y))

/-- Definitional expansion of `TopologicalSuspension.upperCap`. -/
lemma upperCap_def : upperCap Y = ({south Y}ᶜ : Set (TopologicalSuspension Y)) := (rfl)

/-- The open lower cap $U_- = \Sigma Y \setminus \{N\}$ complementing the north pole. -/
def lowerCap : Set (TopologicalSuspension Y) := ({north Y}ᶜ : Set (TopologicalSuspension Y))

/-- Definitional expansion of `TopologicalSuspension.lowerCap`. -/
lemma lowerCap_def : lowerCap Y = ({north Y}ᶜ : Set (TopologicalSuspension Y)) := (rfl)

/-- The north pole `north Y` belongs to the upper cap `upperCap Y`. -/
@[simp] lemma north_mem_upperCap : north Y ∈ upperCap Y := north_ne_south

/-- The south pole `south Y` does not belong to the upper cap `upperCap Y`. -/
@[simp] lemma south_notMem_upperCap : south Y ∉ upperCap Y := not_not_intro rfl

/-- The south pole `south Y` belongs to the lower cap `lowerCap Y`. -/
@[simp] lemma south_mem_lowerCap : south Y ∈ lowerCap Y := south_ne_north

/-- The north pole `north Y` does not belong to the lower cap `lowerCap Y`. -/
@[simp] lemma north_notMem_lowerCap : north Y ∉ lowerCap Y := not_not_intro rfl

/-- The caps $U_+$ and $U_-$ cover $\Sigma Y$. -/
theorem upperCap_union_lowerCap : upperCap Y ∪ lowerCap Y = Set.univ := by
  ext z
  simp only [upperCap, lowerCap, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_contra! h
  exact south_ne_north (h.1.symm.trans h.2)

private def upperCapHalfCyl : Set (I × Y) :=
  {p | p.1 ≠ 1}

end CapSets

variable (X)

/-- A meridian point `mkSusp X (t, x)` belongs to `upperCap X` iff `t ≠ 1`. -/
@[simp, grind =] lemma mkSusp_mem_upperCap_iff {t : I} {x : X} :
    mkSusp X (t, x) ∈ upperCap X ↔ t ≠ 1 := not_congr mkSusp_eq_south_iff

/-- A meridian point `mkSusp X (t, x)` belongs to `lowerCap X` iff `t ≠ 0`. -/
@[simp, grind =] lemma mkSusp_mem_lowerCap_iff {t : I} {x : X} :
    mkSusp X (t, x) ∈ lowerCap X ↔ t ≠ 0 := not_congr mkSusp_eq_north_iff

/-- The upper cap $U_+$ is open in $\Sigma X$. -/
theorem isOpen_upperCap : IsOpen (upperCap X) := isClosed_singleton_south.isOpen_compl

/-- The lower cap $U_-$ is open in $\Sigma X$. -/
theorem isOpen_lowerCap : IsOpen (lowerCap X) := isClosed_singleton_north.isOpen_compl

section
variable {X}

/-- `TopologicalSuspension.map f` maps the open upper cap of $\Sigma X$ into that of
$\Sigma Y$. -/
lemma mapsTo_map_upperCap {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    MapsTo (map f) (upperCap X) (upperCap Y) := by
  intro z hz
  induction z using ind with
  | hnorth => exact north_mem_upperCap Y
  | hsouth => exact (hz rfl).elim
  | hmerid q => exact (mkSusp_mem_upperCap_iff Y).2 ((mkSusp_mem_upperCap_iff X).1 hz)

/-- `TopologicalSuspension.map f` maps the open lower cap of $\Sigma X$ into that of
$\Sigma Y$. -/
lemma mapsTo_map_lowerCap {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    MapsTo (map f) (lowerCap X) (lowerCap Y) := by
  intro z hz
  induction z using ind with
  | hnorth => exact (hz rfl).elim
  | hsouth => exact south_mem_lowerCap Y
  | hmerid q => exact (mkSusp_mem_lowerCap_iff Y).2 ((mkSusp_mem_lowerCap_iff X).1 hz)

end

private lemma isOpen_upperCapHalfCyl : IsOpen (upperCapHalfCyl X) :=
  (isClosed_singleton.preimage continuous_fst).isOpen_compl

private def upperCapQuotMap : Unit ⊕ upperCapHalfCyl X → upperCap X :=
  Sum.elim (fun _ ↦ ⟨north X, north_mem_upperCap X⟩)
    (fun p ↦ ⟨mkSusp X p.val, (mkSusp_mem_upperCap_iff X).2 p.property⟩)

private lemma isQuotientMap_upperCapQuotMap :
    IsQuotientMap (upperCapQuotMap X) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun S ↦ ⟨?_, fun hS ↦ ?_⟩⟩
  · rintro ⟨z, hz⟩
    induction z using ind with
    | hnorth => exact ⟨.inl (), rfl⟩
    | hsouth => exact (hz rfl).elim
    | hmerid q => exact ⟨.inr ⟨q, (mkSusp_mem_upperCap_iff X).1 hz⟩, rfl⟩
  · exact fun hS ↦ hS.preimage (continuous_sum_dom.2 ⟨continuous_const,
      ((mkSusp X).continuous.comp continuous_subtypeVal).subtype_mk _⟩)
  · rw [← isOpen_compl_iff] at hS ⊢
    have hS' : IsOpen (upperCapQuotMap X ⁻¹' Sᶜ) := hS
    rw [isOpen_sum_iff] at hS'
    obtain ⟨-, hScyl⟩ := hS'
    let U : Set (TopologicalSuspension X) := Subtype.val '' Sᶜ
    suffices IsOpen U by
      have heq : Subtype.val ⁻¹' U = Sᶜ := preimage_image_eq Sᶜ Subtype.val_injective
      exact heq ▸ this.preimage continuous_subtypeVal
    rw [isOpen_iff_preimage]
    have hsub : mkSusp X ⁻¹' U ⊆ upperCapHalfCyl X := by
      rintro ⟨t, x⟩ ⟨⟨z, hz⟩, -, hzp⟩
      change z = mkSusp X (t, x) at hzp
      rw [hzp] at hz
      exact (mkSusp_mem_upperCap_iff X).1 hz
    have hpre : (Subtype.val : upperCapHalfCyl X → I × X) ⁻¹' (mkSusp X ⁻¹' U) =
        Sum.inr ⁻¹' (upperCapQuotMap X ⁻¹' Sᶜ) := by
      ext p
      simp only [mem_preimage, upperCapQuotMap, Sum.elim_inr, U]
      refine ⟨fun ⟨s, hs, hsp⟩ ↦ ?_, fun hp ↦ ⟨_, hp, rfl⟩⟩
      have heq : s = ⟨mkSusp X p.val, (mkSusp_mem_upperCap_iff X).2 p.property⟩ := Subtype.ext hsp
      exact heq ▸ hs
    have himg : (Subtype.val : upperCapHalfCyl X → I × X) ''
        ((Subtype.val : upperCapHalfCyl X → I × X) ⁻¹' (mkSusp X ⁻¹' U)) = mkSusp X ⁻¹' U := by
      ext p
      exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp ↦ ⟨⟨p, hsub hp⟩, hp, rfl⟩⟩
    rw [← himg]
    exact (isOpen_upperCapHalfCyl X).isOpenMap_subtypeVal _ (hpre ▸ hScyl)

private lemma convexComb_zero_ne_one {t s : I} (ht : t ≠ 1) :
    Icc.convexComb t 0 s ≠ 1 := by
  intro h1
  have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.2 ht)
  have hval : (Icc.convexComb t 0 s : ℝ) = 1 := congrArg Subtype.val h1
  rw [Icc.coe_convexComb, Icc.coe_zero, mul_zero, add_zero] at hval
  nlinarith [s.property.1, s.property.2, t.property.1]

private def upperCapScaleRaw (s : I) :
    Unit ⊕ upperCapHalfCyl X → upperCap X
  | .inl _ => ⟨north X, north_mem_upperCap X⟩
  | .inr p =>
    ⟨mkSusp X (Icc.convexComb p.val.1 0 s, p.val.2),
      (mkSusp_mem_upperCap_iff X).2 (convexComb_zero_ne_one p.property)⟩

private lemma upperCapScaleRaw_congr (s : I) {a b : Unit ⊕ upperCapHalfCyl X}
    (hab : upperCapQuotMap X a = upperCapQuotMap X b) :
    upperCapScaleRaw X s a = upperCapScaleRaw X s b := by
  have hval := congrArg Subtype.val hab
  rcases a with ⟨⟩ | ⟨⟨t₁, x₁⟩, ht₁⟩ <;> rcases b with ⟨⟩ | ⟨⟨t₂, x₂⟩, ht₂⟩
  · rfl
  · simp only [upperCapQuotMap, Sum.elim_inl, Sum.elim_inr, north_eq_mkSusp_iff] at hval
    subst hval; simp [upperCapScaleRaw]
  · simp only [upperCapQuotMap, Sum.elim_inl, Sum.elim_inr, mkSusp_eq_north_iff] at hval
    subst hval; simp [upperCapScaleRaw]
  · simp only [upperCapQuotMap, Sum.elim_inr, mkSusp_eq_mkSusp_iff] at hval
    rcases hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, -⟩
    · rfl
    · simp [upperCapScaleRaw]
    · exact absurd h1 ht₁

private def upperCapHomotopyFun (q : I × upperCap X) : upperCap X :=
  upperCapScaleRaw X q.1 (Function.surjInv (isQuotientMap_upperCapQuotMap X).surjective q.2)

private lemma upperCapHomotopyFun_quot (s : I) (a : Unit ⊕ upperCapHalfCyl X) :
    upperCapHomotopyFun X (s, upperCapQuotMap X a) = upperCapScaleRaw X s a :=
  upperCapScaleRaw_congr X s (Function.surjInv_eq (isQuotientMap_upperCapQuotMap X).surjective _)

private lemma continuous_upperCapHomotopyFun : Continuous (upperCapHomotopyFun X) := by
  refine (isQuotientMap_upperCapQuotMap X).continuous_lift_prod_right ?_
  have hcongr : (fun q : I × (Unit ⊕ upperCapHalfCyl X) ↦
      upperCapHomotopyFun X (q.1, upperCapQuotMap X q.2)) =
      fun q ↦ upperCapScaleRaw X q.1 q.2 :=
    funext fun q ↦ upperCapHomotopyFun_quot X q.1 q.2
  rw [hcongr, ← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  refine ⟨continuous_const, ?_⟩
  exact (((mkSusp X).continuous.comp
    ((Icc.continuous_convexComb_prod.comp
      (((continuous_fst.comp continuous_subtypeVal).comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))).prodMk
      ((continuous_snd.comp continuous_subtypeVal).comp continuous_snd)))).subtype_mk _

/-- The open upper cap $U_+ = \Sigma X \setminus \{S\}$ is contractible. -/
instance contractibleSpace_upperCap : ContractibleSpace (upperCap X) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨⟨north X, north_mem_upperCap X⟩, ⟨{
    toFun := upperCapHomotopyFun X
    continuous_toFun := continuous_upperCapHomotopyFun X
    map_zero_left := fun u ↦ by
      obtain ⟨a, rfl⟩ := (isQuotientMap_upperCapQuotMap X).surjective u
      rw [upperCapHomotopyFun_quot]
      rcases a with ⟨⟩ | p <;> simp [upperCapScaleRaw, upperCapQuotMap]
    map_one_left := fun u ↦ by
      obtain ⟨a, rfl⟩ := (isQuotientMap_upperCapQuotMap X).surjective u
      rw [upperCapHomotopyFun_quot]
      rcases a with ⟨⟩ | p <;> simp [upperCapScaleRaw] }⟩⟩

private lemma symmHomeomorph_mem_lowerCap (u : upperCap X) :
    symmHomeomorph X u.val ∈ lowerCap X :=
  fun h ↦ u.property ((symmMap_involutive X u.val).symm.trans (congrArg (symmMap X) h))

private lemma symmHomeomorph_mem_upperCap (v : lowerCap X) :
    symmHomeomorph X v.val ∈ upperCap X :=
  fun h ↦ v.property ((symmMap_involutive X v.val).symm.trans (congrArg (symmMap X) h))

/-- Pole reflection carries the upper cap $U_+$ homeomorphically onto the lower cap $U_-$. -/
def upperCapHomeomorphLowerCap : upperCap X ≃ₜ lowerCap X where
  toFun u := ⟨symmHomeomorph X u.val, symmHomeomorph_mem_lowerCap X u⟩
  invFun v := ⟨symmHomeomorph X v.val, symmHomeomorph_mem_upperCap X v⟩
  left_inv u := Subtype.ext (symmMap_involutive X u.val)
  right_inv v := Subtype.ext (symmMap_involutive X v.val)
  continuous_toFun := ((symmHomeomorph X).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((symmHomeomorph X).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The open lower cap $U_- = \Sigma X \setminus \{N\}$ is contractible. -/
instance contractibleSpace_lowerCap : ContractibleSpace (lowerCap X) :=
  (upperCapHomeomorphLowerCap X).symm.contractibleSpace

private lemma mem_Ioo_of_ne_zero_ne_one {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne t.property.1 (Subtype.coe_ne_coe.2 ht0).symm,
    lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.2 ht1)⟩

private def openIntervalToUnit (t : Set.Ioo (0 : ℝ) 1) : I :=
  ⟨t.val, le_of_lt t.property.1, le_of_lt t.property.2⟩

private lemma openIntervalToUnit_ne_zero (t : Set.Ioo (0 : ℝ) 1) : openIntervalToUnit t ≠ 0 :=
  Subtype.coe_ne_coe.1 (ne_of_gt t.property.1)

private lemma openIntervalToUnit_ne_one (t : Set.Ioo (0 : ℝ) 1) : openIntervalToUnit t ≠ 1 :=
  Subtype.coe_ne_coe.1 (ne_of_lt t.property.2)

private lemma continuous_openIntervalToUnit : Continuous openIntervalToUnit :=
  continuous_subtypeVal.subtype_mk _

private def capInterFromProd (p : Set.Ioo (0 : ℝ) 1 × X) :
    (upperCap X ∩ lowerCap X : Set (TopologicalSuspension X)) :=
  ⟨mkSusp X (openIntervalToUnit p.1, p.2),
    ⟨(mkSusp_mem_upperCap_iff X).2 (openIntervalToUnit_ne_one p.1),
      (mkSusp_mem_lowerCap_iff X).2 (openIntervalToUnit_ne_zero p.1)⟩⟩

private lemma continuous_capInterFromProd : Continuous (capInterFromProd X) :=
  ((mkSusp X).continuous.comp
    ((continuous_openIntervalToUnit.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

private lemma surjective_capInterFromProd : Function.Surjective (capInterFromProd X) := by
  rintro ⟨z, hzU, hzL⟩
  induction z using ind with
  | hnorth => exact (hzL rfl).elim
  | hsouth => exact (hzU rfl).elim
  | hmerid q =>
    rcases q with ⟨t, x⟩
    have ht1 : t ≠ 1 := (mkSusp_mem_upperCap_iff X).1 hzU
    have ht0 : t ≠ 0 := (mkSusp_mem_lowerCap_iff X).1 hzL
    refine ⟨(⟨(t : ℝ), mem_Ioo_of_ne_zero_ne_one ht0 ht1⟩, x), Subtype.ext ?_⟩
    rfl

private lemma injective_capInterFromProd : Function.Injective (capInterFromProd X) := by
  rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ heq
  have hval : mkSusp X (openIntervalToUnit t₁, x₁) = mkSusp X (openIntervalToUnit t₂, x₂) :=
    congrArg Subtype.val heq
  rw [mkSusp_eq_mkSusp_iff] at hval
  rcases hval with ⟨ht, rfl⟩ | ⟨h0, -⟩ | ⟨h1, -⟩
  · exact Prod.ext (Subtype.ext (congrArg (Subtype.val : I → ℝ) ht)) rfl
  · exact absurd h0 (openIntervalToUnit_ne_zero t₁)
  · exact absurd h1 (openIntervalToUnit_ne_one t₁)

private lemma isQuotientMap_capInterFromProd : IsQuotientMap (capInterFromProd X) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨surjective_capInterFromProd X,
    fun S ↦ ⟨fun hS ↦ hS.preimage (continuous_capInterFromProd X), fun hS ↦ ?_⟩⟩
  rw [← isOpen_compl_iff] at hS ⊢
  have hS' : IsOpen (capInterFromProd X ⁻¹' Sᶜ) := hS
  let U : Set (TopologicalSuspension X) := Subtype.val '' Sᶜ
  suffices IsOpen U by
    have heq : Subtype.val ⁻¹' U = Sᶜ := preimage_image_eq Sᶜ Subtype.val_injective
    exact heq ▸ this.preimage continuous_subtypeVal
  rw [isOpen_iff_preimage]
  let V : Set (I × X) := {p | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
  have hV_open : IsOpen V :=
    isOpen_Ioo.preimage (continuous_subtypeVal.comp continuous_fst)
  let eV : V ≃ₜ Set.Ioo (0 : ℝ) 1 × X :=
    { toFun := fun p ↦ (⟨(p.val.1 : ℝ), p.property⟩, p.val.2)
      invFun := fun q ↦ ⟨(openIntervalToUnit q.1, q.2), q.1.property⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
      right_inv := fun q ↦ Prod.ext (Subtype.ext rfl) rfl
      continuous_toFun :=
        (((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk
          _).prodMk (continuous_snd.comp continuous_subtypeVal))
      continuous_invFun :=
        ((continuous_openIntervalToUnit.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
  have hsub : mkSusp X ⁻¹' U ⊆ V := by
    rintro ⟨t, x⟩ ⟨⟨z, hzU, hzL⟩, -, hzp⟩
    change z = mkSusp X (t, x) at hzp
    rw [hzp] at hzU hzL
    exact mem_Ioo_of_ne_zero_ne_one
      ((mkSusp_mem_lowerCap_iff X).1 hzL) ((mkSusp_mem_upperCap_iff X).1 hzU)
  have hpre : (Subtype.val : V → I × X) ⁻¹' (mkSusp X ⁻¹' U) =
      eV ⁻¹' (capInterFromProd X ⁻¹' Sᶜ) := by
    ext p
    simp only [mem_preimage, U]
    refine ⟨fun ⟨w, hwS, hwp⟩ ↦ ?_, fun hp ↦ ⟨capInterFromProd X (eV p), hp, rfl⟩⟩
    have heq : capInterFromProd X (eV p) = w := Subtype.ext hwp.symm
    exact heq ▸ hwS
  have himg : (Subtype.val : V → I × X) ''
      ((Subtype.val : V → I × X) ⁻¹' (mkSusp X ⁻¹' U)) = mkSusp X ⁻¹' U := by
    ext p
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp ↦ ⟨⟨p, hsub hp⟩, hp, rfl⟩⟩
  rw [← himg]
  exact hV_open.isOpenMap_subtypeVal _ (hpre ▸ hS'.preimage eV.continuous)

/-- Explicit homeomorphism $(U_+ \cap U_-) \simeq_{\mathrm{t}} (0, 1) \times X$ between the
intersection of the pole complements and the open equatorial cylinder, valid unconditionally for
all topological spaces $X$ (including $X = \emptyset$). -/
def capInterHomeomorph :
    (upperCap X ∩ lowerCap X : Set (TopologicalSuspension X)) ≃ₜ Set.Ioo (0 : ℝ) 1 × X :=
  ((isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_capInterFromProd X, injective_capInterFromProd X⟩).homeomorph).symm

/-- Coercion of `(capInterHomeomorph X).symm p` into `TopologicalSuspension X` equals the meridian
point `mkSusp X (p.1, p.2)`. -/
@[simp, grind =]
lemma capInterHomeomorph_symm_apply_coe (p : Set.Ioo (0 : ℝ) 1 × X) :
    ((capInterHomeomorph X).symm p : TopologicalSuspension X) =
      mkSusp X (⟨p.1.val, le_of_lt p.1.property.1, le_of_lt p.1.property.2⟩, p.2) := (rfl)

/-- Evaluating `capInterHomeomorph X` at an interior meridian point `mkSusp X (t, x)` (`t ≠ 0, 1`)
recovers `(t, x)`. -/
@[simp]
lemma capInterHomeomorph_mkSusp {t : I} (x : X) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    capInterHomeomorph X
        ⟨mkSusp X (t, x), ⟨(mkSusp_mem_upperCap_iff X).2 ht1,
          (mkSusp_mem_lowerCap_iff X).2 ht0⟩⟩ =
      (⟨(t : ℝ), lt_of_le_of_ne t.property.1 (Subtype.coe_ne_coe.2 ht0).symm,
        lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.2 ht1)⟩, x) := by
  apply (capInterHomeomorph X).symm.injective
  rw [Homeomorph.symm_apply_apply]
  rfl

section
variable {X}

/-- Naturality of the equatorial band homeomorphism `capInterHomeomorph` under
`TopologicalSuspension.map f`. -/
lemma capInterHomeomorph_map {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))
    (w : (upperCap X ∩ lowerCap X : Set (TopologicalSuspension X))) :
    capInterHomeomorph Y
        ⟨map f w.val, ((mapsTo_map_upperCap f).inter_inter (mapsTo_map_lowerCap f)) w.property⟩ =
      ((capInterHomeomorph X w).1, f (capInterHomeomorph X w).2) := by
  obtain ⟨p, rfl⟩ := (capInterHomeomorph X).symm.surjective w
  rw [Homeomorph.apply_symm_apply]
  have hmap : (⟨map f ((capInterHomeomorph X).symm p).val,
        ((mapsTo_map_upperCap f).inter_inter (mapsTo_map_lowerCap f))
          ((capInterHomeomorph X).symm p).property⟩ :
        (upperCap Y ∩ lowerCap Y : Set (TopologicalSuspension Y))) =
      (capInterHomeomorph Y).symm (p.1, f p.2) := by
    apply Subtype.ext
    simp [capInterHomeomorph_symm_apply_coe]
  rw [hmap, Homeomorph.apply_symm_apply]

end

end OpenCover

end TopologicalSuspension

end TopologicalSuspension

end TauCeti

namespace ContinuousMap

open TauCeti unitInterval

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- A homotopy $H \colon f_0 \simeq f_1$ induces a homotopy
$\Sigma H \colon \Sigma f_0 \simeq \Sigma f_1$ on unreduced suspensions. -/
def Homotopy.suspension {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) :
    (TopologicalSuspension.map f₀).Homotopy (TopologicalSuspension.map f₁) where
  toFun q := TopologicalSuspension.map (H.curry q.1) q.2
  continuous_toFun := by
    rw [TopologicalSuspension.continuous_prod_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [TopologicalSuspension.map_north]
      exact continuous_const
    · simp only [TopologicalSuspension.map_south]
      exact continuous_const
    · simp only [TopologicalSuspension.map_mkSusp, Homotopy.curry_apply]
      exact (TopologicalSuspension.mkSusp Y).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  map_zero_left z := by induction z using TopologicalSuspension.ind <;> simp
  map_one_left z := by induction z using TopologicalSuspension.ind <;> simp

/-- The suspended homotopy `H.suspension` sends `north X` to `north Y` at every time `s : I`. -/
@[simp, grind =] lemma Homotopy.suspension_north {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (s : I) :
    H.suspension (s, TopologicalSuspension.north X) = TopologicalSuspension.north Y := (rfl)

/-- The suspended homotopy `H.suspension` sends `south X` to `south Y` at every time `s : I`. -/
@[simp, grind =] lemma Homotopy.suspension_south {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (s : I) :
    H.suspension (s, TopologicalSuspension.south X) = TopologicalSuspension.south Y := (rfl)

/-- The suspended homotopy `H.suspension` acts on a meridian point `mkSusp X p` via `H (s, p.2)`.
-/
@[simp, grind =] lemma Homotopy.suspension_mkSusp {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (s : I)
    (p : I × X) : H.suspension (s, TopologicalSuspension.mkSusp X p) =
      TopologicalSuspension.mkSusp Y (p.1, H (s, p.2)) := (rfl)

/-- A homotopy equivalence $e \colon X \simeq_{\mathrm{h}} Y$ induces a homotopy equivalence
$\Sigma e \colon \Sigma X \simeq_{\mathrm{h}} \Sigma Y$. -/
def HomotopyEquiv.suspension (e : X ≃ₕ Y) :
    TopologicalSuspension X ≃ₕ TopologicalSuspension Y where
  toFun := TopologicalSuspension.map e.toFun
  invFun := TopologicalSuspension.map e.invFun
  left_inv := by
    rw [TopologicalSuspension.map_comp, ← TopologicalSuspension.map_id]
    exact ⟨e.left_inv.some.suspension⟩
  right_inv := by
    rw [TopologicalSuspension.map_comp, ← TopologicalSuspension.map_id]
    exact ⟨e.right_inv.some.suspension⟩

/-- Evaluating `e.suspension` agrees with `TopologicalSuspension.map e.toFun`. -/
@[simp, grind =] lemma HomotopyEquiv.suspension_apply (e : X ≃ₕ Y) (z : TopologicalSuspension X) :
    e.suspension z = TopologicalSuspension.map e.toFun z := (rfl)

/-- Evaluating `e.suspension.symm` agrees with `TopologicalSuspension.map e.invFun`. -/
@[simp, grind =] lemma HomotopyEquiv.suspension_symm_apply (e : X ≃ₕ Y)
    (z : TopologicalSuspension Y) :
    e.suspension.symm z = TopologicalSuspension.map e.invFun z := (rfl)

end ContinuousMap

namespace TauCeti

open CategoryTheory Limits AlgebraicTopology Set Topology unitInterval

section SuspensionIsomorphism

/-- Straight-line homotopy equivalence $(0, 1) \times X \simeq_{\mathrm{h}} X$ given by
second-factor
projection and inclusion at height $1 / 2$, valid unconditionally for all topological spaces $X$. -/
def openIntervalProdHomotopyEquiv (X : Type w) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv (Set.Ioo (0 : ℝ) 1 × X) X where
  toFun := ⟨Prod.snd, continuous_snd⟩
  invFun := ⟨fun x ↦ (⟨1 / 2, by norm_num⟩, x), continuous_const.prodMk continuous_id⟩
  left_inv := ⟨ContinuousMap.Homotopy.symm {
    toFun := fun q ↦
      (⟨(1 - (q.1 : ℝ)) * (q.2.1 : ℝ) + (q.1 : ℝ) * (1 / 2),
        by
          rcases lt_or_eq_of_le (q.1.property.2 : (q.1 : ℝ) ≤ 1) with hs1 | hs1
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs1) q.2.1.property.1)
              (mul_nonneg q.1.property.1 (by norm_num))
          · rw [hs1]; norm_num,
        by
          have hsub : 1 - ((1 - (q.1 : ℝ)) * (q.2.1 : ℝ) + (q.1 : ℝ) * (1 / 2)) =
              (1 - (q.1 : ℝ)) * (1 - (q.2.1 : ℝ)) + (q.1 : ℝ) * (1 / 2) := by ring
          have hpos : 0 < (1 - (q.1 : ℝ)) * (1 - (q.2.1 : ℝ)) + (q.1 : ℝ) * (1 / 2) := by
            rcases lt_or_eq_of_le (q.1.property.2 : (q.1 : ℝ) ≤ 1) with hs1 | hs1
            · exact add_pos_of_pos_of_nonneg
                (mul_pos (sub_pos.2 hs1) (sub_pos.2 q.2.1.property.2))
                (mul_nonneg q.1.property.1 (by norm_num))
            · rw [hs1]; norm_num
          linarith⟩, q.2.2)
    continuous_toFun :=
      ((((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).add
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd)
    map_zero_left := fun p ↦ Prod.ext (Subtype.ext (by
      change (1 - ((0 : I) : ℝ)) * (p.1 : ℝ) + ((0 : I) : ℝ) * (1 / 2) = p.1
      rw [Icc.coe_zero]; ring)) rfl
    map_one_left := fun p ↦ Prod.ext (Subtype.ext (by
      change (1 - ((1 : I) : ℝ)) * (p.1 : ℝ) + ((1 : I) : ℝ) * (1 / 2) = 1 / 2
      rw [Icc.coe_one]; ring)) rfl }⟩
  right_inv := .refl _

/-- Forward map of `openIntervalProdHomotopyEquiv X` is second-coordinate projection. -/
@[simp, grind =] lemma openIntervalProdHomotopyEquiv_apply {X : Type w} [TopologicalSpace X]
    (p : Set.Ioo (0 : ℝ) 1 × X) : openIntervalProdHomotopyEquiv X p = p.2 := (rfl)

/-- Inverse map of `openIntervalProdHomotopyEquiv X` inserts height `1 / 2`. -/
@[simp, grind =] lemma openIntervalProdHomotopyEquiv_symm_apply {X : Type w} [TopologicalSpace X]
    (x : X) : (openIntervalProdHomotopyEquiv X).symm x = (⟨1 / 2, by norm_num⟩, x) := (rfl)

/-- Naturality square in `TopCat` relating the equatorial band restriction of $\Sigma f$,
`TopologicalSuspension.capInterHomeomorph`, and `openIntervalProdHomotopyEquiv`. -/
lemma TopologicalSuspension.openIntervalProdHomotopyEquiv_comp_capInterHomeomorph_map
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    TopCat.ofHom
        ⟨((TopologicalSuspension.mapsTo_map_upperCap f).inter_inter
            (TopologicalSuspension.mapsTo_map_lowerCap f)).restrict,
          (TopologicalSuspension.map f).continuous.restrict
            ((TopologicalSuspension.mapsTo_map_upperCap f).inter_inter
              (TopologicalSuspension.mapsTo_map_lowerCap f))⟩ ≫
        (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph Y)).hom ≫
        TopCat.ofHom (openIntervalProdHomotopyEquiv Y).toFun =
      (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)).hom ≫
        TopCat.ofHom (openIntervalProdHomotopyEquiv X).toFun ≫
        TopCat.ofHom f := by
  rw [TopCat.isoOfHomeo_hom, TopCat.isoOfHomeo_hom]
  ext w
  exact congrArg Prod.snd (TopologicalSuspension.capInterHomeomorph_map f w)

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- Whenever $X$ is nonempty, $\Sigma X$ is path-connected and its reduced zeroth singular homology
$\widetilde{H}_0(\Sigma X; R)$ vanishes. -/
theorem isZero_reducedSingularHomology_zero_topologicalSuspension (X : Type w)
    [TopologicalSpace X] [Nonempty X] :
    IsZero ((reducedSingularHomologyFunctor R 0).obj (TopCat.of (TopologicalSuspension X))) :=
  isZero_reducedSingularHomologyFunctor_zero R (TopCat.of (TopologicalSuspension X))

private abbrev suspOrdinaryEqSSet (X : Type w) [TopologicalSpace X] (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of (TopologicalSuspension X)) =
      (TopCat.toSSet.obj (TopCat.of (TopologicalSuspension X))).homology R n := rfl

private lemma eqToIso_suspOrdinaryEqSSet_hom_comp (X : Type w) [TopologicalSpace X] (n : ℕ)
    {M : A} (g : (TopCat.toSSet.obj (TopCat.of (TopologicalSuspension X))).homology R n ⟶ M) :
    (eqToIso (suspOrdinaryEqSSet R X n)).hom ≫ g = g := by
  change 𝟙 _ ≫ g = g
  exact Category.id_comp g

/-- **Natural Mayer--Vietoris suspension isomorphism**
$\sigma_{X, n} \colon \widetilde{H}_{n+1}(\Sigma X; R) \xrightarrow{\sim} \widetilde{H}_n(X; R)$
for any topological space $X$ (including $X = \emptyset$) and any degree $n \in \mathbb{N}$. -/
def topologicalSuspensionReducedHomologyIso (X : Type w) [TopologicalSpace X] (n : ℕ) :
    (reducedSingularHomologyFunctor R (n + 1)).obj (TopCat.of (TopologicalSuspension X)) ≅
      (reducedSingularHomologyFunctor R n).obj (TopCat.of X) :=
  (reducedSingularHomologySuccIso R n).app (TopCat.of (TopologicalSuspension X)) ≪≫
    eqToIso (suspOrdinaryEqSSet R X (n + 1)) ≪≫
    asIso (TopCat.reducedMayerVietorisδ R (X := TopCat.of (TopologicalSuspension X))
      (TopologicalSuspension.isOpen_upperCap X)
      (TopologicalSuspension.isOpen_lowerCap X)
      (TopologicalSuspension.upperCap_union_lowerCap X) n) ≪≫
    (reducedSingularHomologyFunctor R n).mapIso
      (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)) ≪≫
    (openIntervalProdHomotopyEquiv X).reducedSingularHomologyIso R n

/-- Explicit formula for the forward morphism of `topologicalSuspensionReducedHomologyIso R X n` as
the composite of the reduced inclusion, Mayer–Vietoris connecting morphism, equatorial
homeomorphism, and interval projection. -/
lemma topologicalSuspensionReducedHomologyIso_hom (X : Type w) [TopologicalSpace X] (n : ℕ) :
    (topologicalSuspensionReducedHomologyIso R X n).hom =
      (reducedSingularHomologyι R (n + 1)).app (TopCat.of (TopologicalSuspension X)) ≫
        TopCat.reducedMayerVietorisδ R (X := TopCat.of (TopologicalSuspension X))
          (TopologicalSuspension.isOpen_upperCap X)
          (TopologicalSuspension.isOpen_lowerCap X)
          (TopologicalSuspension.upperCap_union_lowerCap X) n ≫
        (reducedSingularHomologyFunctor R n).map
          (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)).hom ≫
        (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (openIntervalProdHomotopyEquiv X).toFun) := by
  simp only [topologicalSuspensionReducedHomologyIso, Iso.trans_hom, Iso.app_hom,
    reducedSingularHomologySuccIso_hom, Functor.mapIso_hom,
    ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom,
    eqToIso_suspOrdinaryEqSSet_hom_comp, asIso_hom]
  rfl

/-- **Naturality of the Mayer--Vietoris suspension isomorphism**: for every continuous map
$f \colon X \to Y$ and every $n \in \mathbb{N}$,
$\sigma_{Y, n} \circ \widetilde{H}_{n+1}(\Sigma f; R) =
\widetilde{H}_n(f; R) \circ \sigma_{X, n}$. -/
@[reassoc]
theorem topologicalSuspensionReducedHomologyIso_hom_naturality
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (reducedSingularHomologyFunctor R (n + 1)).map
          (TopCat.ofHom (TopologicalSuspension.map f)) ≫
        (topologicalSuspensionReducedHomologyIso R Y n).hom =
      (topologicalSuspensionReducedHomologyIso R X n).hom ≫
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) := by
  let g : TopCat.of (TopologicalSuspension X) ⟶ TopCat.of (TopologicalSuspension Y) :=
    TopCat.ofHom (TopologicalSuspension.map f)
  have hU : MapsTo g (TopologicalSuspension.upperCap X) (TopologicalSuspension.upperCap Y) :=
    TopologicalSuspension.mapsTo_map_upperCap f
  have hV : MapsTo g (TopologicalSuspension.lowerCap X) (TopologicalSuspension.lowerCap Y) :=
    TopologicalSuspension.mapsTo_map_lowerCap f
  rw [topologicalSuspensionReducedHomologyIso_hom, topologicalSuspensionReducedHomologyIso_hom]
  have hι : (reducedSingularHomologyFunctor R (n + 1)).map g ≫
      (reducedSingularHomologyι R (n + 1)).app (TopCat.of (TopologicalSuspension Y)) =
      (reducedSingularHomologyι R (n + 1)).app (TopCat.of (TopologicalSuspension X)) ≫
        SSet.homologyMap (TopCat.toSSet.map g) R (n + 1) :=
    (reducedSingularHomologyι R (n + 1)).naturality g
  have hδ := TopCat.reducedMayerVietorisδ_naturality R
    (X := TopCat.of (TopologicalSuspension X))
    (TopologicalSuspension.isOpen_upperCap X)
    (TopologicalSuspension.isOpen_lowerCap X)
    (TopologicalSuspension.upperCap_union_lowerCap X)
    (TopologicalSuspension.isOpen_upperCap Y)
    (TopologicalSuspension.isOpen_lowerCap Y)
    (TopologicalSuspension.upperCap_union_lowerCap Y)
    g hU hV n
  have hproj : (reducedSingularHomologyFunctor R n).map
        (TopCat.ofHom ⟨(hU.inter_inter hV).restrict,
          g.hom.continuous.restrict (hU.inter_inter hV)⟩) ≫
      (reducedSingularHomologyFunctor R n).map
        (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph Y)).hom ≫
      (reducedSingularHomologyFunctor R n).map
        (TopCat.ofHom (openIntervalProdHomotopyEquiv Y).toFun) =
      ((reducedSingularHomologyFunctor R n).map
        (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)).hom ≫
      (reducedSingularHomologyFunctor R n).map
        (TopCat.ofHom (openIntervalProdHomotopyEquiv X).toFun)) ≫
      (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) := by
    simp only [← Functor.map_comp, Category.assoc]
    exact congrArg (reducedSingularHomologyFunctor R n).map
      (TopologicalSuspension.openIntervalProdHomotopyEquiv_comp_capInterHomeomorph_map f)
  let ι_X := (reducedSingularHomologyι R (n + 1)).app (TopCat.of (TopologicalSuspension X))
  let δ_X := TopCat.reducedMayerVietorisδ R (X := TopCat.of (TopologicalSuspension X))
    (TopologicalSuspension.isOpen_upperCap X) (TopologicalSuspension.isOpen_lowerCap X)
    (TopologicalSuspension.upperCap_union_lowerCap X) n
  let m₁ := (reducedSingularHomologyFunctor R n).map
    (TopCat.isoOfHomeo
      (X := TopCat.of ↥(TopologicalSuspension.upperCap X ∩ TopologicalSuspension.lowerCap X))
      (Y := TopCat.of (Set.Ioo (0 : ℝ) 1 × X))
      (TopologicalSuspension.capInterHomeomorph X)).hom
  let m₂ := (reducedSingularHomologyFunctor R n).map
    (TopCat.ofHom (openIntervalProdHomotopyEquiv X).toFun)
  let mf := (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f)
  refine ((Category.assoc _ _ _).symm.trans ((hι =≫ _).trans (Category.assoc _ _ _))).trans ?_
  refine (congrArg (ι_X ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((hδ.symm =≫ _).trans ((Category.assoc _ _ _).trans (congrArg (δ_X ≫ ·) hproj))))).trans ?_
  exact (congrArg (ι_X ≫ ·) (Category.assoc δ_X (m₁ ≫ m₂) mf).symm).trans
    (Category.assoc ι_X (δ_X ≫ (m₁ ≫ m₂)) mf).symm

end SuspensionIsomorphism

section IteratedSuspension

namespace TopologicalSuspension

/-- The $k$-fold iterated unreduced suspension $\Sigma^k X$ of a space $X$. -/
@[expose] def iter : ℕ → Type u → Type u
  | 0, X => X
  | k + 1, X => TopologicalSuspension (iter k X)

/-- Iterated quotient topology on the $k$-fold suspension $\Sigma^k X$. -/
instance instTopologicalSpaceIter :
    ∀ (k : ℕ) (X : Type u) [TopologicalSpace X], TopologicalSpace (iter k X)
  | 0, _, hX => hX
  | k + 1, X, _ =>
    @instTopologicalSpace (iter k X) (instTopologicalSpaceIter k X)

/-- The `0`-fold iterated suspension of `X` is `X`. -/
@[simp] lemma iter_zero (X : Type u) :
    iter 0 X = X := (rfl)

/-- The `(k + 1)`-fold iterated suspension of `X` is `TopologicalSuspension (iter k X)`. -/
@[simp] lemma iter_succ (k : ℕ) (X : Type u) :
    iter (k + 1) X = TopologicalSuspension (iter k X) := (rfl)

/-- Functorial action $\Sigma^k f \colon \Sigma^k X \to \Sigma^k Y$ on $k$-fold iterated
suspensions. -/
@[expose] def iterMap : ∀ (k : ℕ) {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y],
    C(X, Y) → C(iter k X, iter k Y)
  | 0, _, _, _, _, f => f
  | k + 1, _, _, _, _, f => map (iterMap k f)

/-- On `0`-fold suspensions, `iterMap 0 f` is `f`. -/
@[simp] lemma iterMap_zero {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    iterMap 0 f = f := (rfl)

/-- On `(k + 1)`-fold suspensions, `iterMap (k + 1) f` is `map (iterMap k f)`. -/
@[simp] lemma iterMap_succ (k : ℕ) {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    iterMap (k + 1) f = map (iterMap k f) := (rfl)

/-- `TopologicalSuspension.iterMap k` sends the identity map on `X` to the identity on `iter k X`.
-/
@[simp]
lemma iterMap_id (k : ℕ) (X : Type u) [TopologicalSpace X] :
    iterMap k (ContinuousMap.id X) = ContinuousMap.id (iter k X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterMap_succ, ih]
    exact map_id

/-- Functorial composition law for `TopologicalSuspension.iterMap k`. -/
@[simp]
lemma iterMap_comp (k : ℕ) {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    (iterMap k g).comp (iterMap k f) = iterMap k (g.comp f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (map (iterMap k g)).comp (map (iterMap k f)) =
      map (iterMap k (g.comp f))
    rw [map_comp, ih]

end TopologicalSuspension

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **Iterated Mayer--Vietoris suspension isomorphism**
$\widetilde{H}_{n+k}(\Sigma^k X; R) \xrightarrow{\sim} \widetilde{H}_n(X; R)$ for all
$n, k \in \mathbb{N}$ and all topological spaces $X$. -/
def iteratedTopologicalSuspensionReducedHomologyIso
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    ∀ k : ℕ,
      (reducedSingularHomologyFunctor R (n + k)).obj (TopCat.of (TopologicalSuspension.iter k X)) ≅
        (reducedSingularHomologyFunctor R n).obj (TopCat.of X)
  | 0 => Iso.refl _
  | k + 1 =>
    topologicalSuspensionReducedHomologyIso R (TopologicalSuspension.iter k X) (n + k) ≪≫
      iteratedTopologicalSuspensionReducedHomologyIso X n k

/-- At `k = 0`, the iterated suspension isomorphism is the identity isomorphism. -/
@[simp] lemma iteratedTopologicalSuspensionReducedHomologyIso_zero
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    iteratedTopologicalSuspensionReducedHomologyIso R X n 0 = Iso.refl _ := (rfl)

/-- Recursive step of the iterated suspension isomorphism at `k + 1`. -/
@[simp] lemma iteratedTopologicalSuspensionReducedHomologyIso_succ
    (X : Type w) [TopologicalSpace X] (n k : ℕ) :
    iteratedTopologicalSuspensionReducedHomologyIso R X n (k + 1) =
      topologicalSuspensionReducedHomologyIso R (TopologicalSuspension.iter k X) (n + k) ≪≫
        iteratedTopologicalSuspensionReducedHomologyIso R X n k := (rfl)

/-- **Naturality of the iterated suspension isomorphism** under continuous maps
$f \colon X \to Y$. -/
@[reassoc]
theorem iteratedTopologicalSuspensionReducedHomologyIso_hom_naturality
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n k : ℕ) :
    (reducedSingularHomologyFunctor R (n + k)).map
          (TopCat.ofHom (TopologicalSuspension.iterMap k f)) ≫
        (iteratedTopologicalSuspensionReducedHomologyIso R Y n k).hom =
      (iteratedTopologicalSuspensionReducedHomologyIso R X n k).hom ≫
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) := by
  induction k with
  | zero =>
    change (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) ≫ 𝟙 _ =
      𝟙 _ ≫ (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f)
    rw [Category.comp_id, Category.id_comp]
  | succ k ih =>
    change (reducedSingularHomologyFunctor R ((n + k) + 1)).map
          (TopCat.ofHom (TopologicalSuspension.map (TopologicalSuspension.iterMap k f))) ≫
        ((topologicalSuspensionReducedHomologyIso R (TopologicalSuspension.iter k Y) (n + k)).hom ≫
          (iteratedTopologicalSuspensionReducedHomologyIso R Y n k).hom) =
      ((topologicalSuspensionReducedHomologyIso R (TopologicalSuspension.iter k X) (n + k)).hom ≫
        (iteratedTopologicalSuspensionReducedHomologyIso R X n k).hom) ≫
        (reducedSingularHomologyFunctor R n).map (TopCat.ofHom f)
    rw [← Category.assoc, topologicalSuspensionReducedHomologyIso_hom_naturality,
      Category.assoc, ih, Category.assoc]

end IteratedSuspension

end TauCeti
