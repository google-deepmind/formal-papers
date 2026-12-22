module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers

/-!
# Rigid Vertex Stabilizers, Canonical Rigid Lifts, and Disjoint Commutativity

This module develops rigid vertex stabilizers, canonical rigid lifts, and disjoint-subtree
commutativity for subgroups of rooted tree automorphism groups `TreeAut X`, building on
`PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers`:

1. **Rigid vertex stabilizers (`TreeAut.rigidVertexStabilizer`)**:
   The subgroup $\mathrm{Rist}_G(v) = \{g \in G \mid \forall u \in X^*,\;
   v \not\le_{\mathrm{pref}} u \implies g(u) = u\}$ and the containment
   $\mathrm{Rist}_G(v) \le \mathrm{St}_G(v)$.
2. **Canonical rigid lifts and rigid section isomorphism**:
   The injective homomorphism `rigidLift` with image $\mathrm{Rist}_{\mathrm{Aut}(X^*)}(v)$
   satisfying $\iota_{\emptyset} = \mathrm{id}$, $\iota_{u v} = \iota_u \circ \iota_v$, and
   $\iota_v(h)|_v = h$, together with the canonical group isomorphism
   `rigidVertexStabilizerMulEquiv : rigidVertexStabilizer G v ≃* rigidSectionSubgroup G v` where
   `rigidSectionSubgroup G v = G.comap (rigidLift v)`.
3. **Disjoint-subtree commutativity**:
   Elements supported on prefix-incomparable subtrees commute
   (`commute_of_mem_rigidVertexStabilizer_of_incomparable`).

## Main declarations

- `TreeAut.rigidVertexStabilizer`, `TreeAut.rigidLift`, `TreeAut.rigidLift_injective`,
  `TreeAut.range_rigidLift`, `TreeAut.rigidSectionSubgroup`,
  `TreeAut.rigidSectionSubgroup_eq_comap`, `TreeAut.rigidVertexStabilizerMulEquiv`,
  `TreeAut.commute_of_mem_rigidVertexStabilizer_of_incomparable`
-/

@[expose] public section

namespace TreeAut

/-! ### 1. Rigid Vertex Stabilizers, Canonical Rigid Lifts, and Disjoint Commutativity -/

section RigidStabilizers

variable {X : Type*}

private theorem apply_self_of_forall_not_prefix {g : TreeAut X} {v : List X}
    (hg : ∀ u : List X, ¬ v <+: u → g u = u) : g v = v := by
  by_contra hne
  have hinv_ne : g⁻¹ v ≠ v := fun h ↦ hne (by simpa using (congrArg g h).symm)
  have hnot_pref : ¬ v <+: g⁻¹ v := fun hpref ↦ hinv_ne <| by
    rw [List.prefix_iff_eq_take] at hpref
    exact (hpref.trans (List.take_of_length_le (g⁻¹.length_apply v).le)).symm
  exact hinv_ne (by simpa using (hg (g⁻¹ v) hnot_pref).symm)

/-- Rigid vertex stabilizer $\mathrm{Rist}_G(v) := \{g \in G \mid \forall u \in X^*,\;
v \not\le_{\mathrm{pref}} u \implies g(u) = u\} \le \mathrm{Aut}(X^*)$. -/
def rigidVertexStabilizer (G : Subgroup (TreeAut X)) (v : List X) : Subgroup (TreeAut X) where
  carrier := {g | g ∈ G ∧ ∀ u : List X, ¬ v <+: u → g u = u}
  one_mem' := ⟨G.one_mem, fun u _ ↦ one_apply u⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨G.mul_mem hg₁.1 hg₂.1, fun u hu ↦ by
    rw [mul_apply, hg₂.2 u hu, hg₁.2 u hu]⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, fun u hu ↦ by
    have hv : g v = v := apply_self_of_forall_not_prefix hg.2
    have hnot : ¬ v <+: g⁻¹ u := fun hp ↦ hu (by simpa [hv] using g.isPrefix_apply hp)
    exact ((apply_inv_self g u).symm.trans (hg.2 (g⁻¹ u) hnot)).symm⟩

/-- Definitional unfolding of the carrier of `rigidVertexStabilizer G v`. -/
theorem rigidVertexStabilizer_def (G : Subgroup (TreeAut X)) (v : List X) :
    (rigidVertexStabilizer G v : Set (TreeAut X)) =
      {g | g ∈ G ∧ ∀ u : List X, ¬ v <+: u → g u = u} := rfl

/-- An element `g` lies in `rigidVertexStabilizer G v` iff `g ∈ G` and `g` fixes every word
outside the subtree below `v`. -/
@[simp, grind =]
theorem mem_rigidVertexStabilizer_iff {G : Subgroup (TreeAut X)} {v : List X} {g : TreeAut X} :
    g ∈ rigidVertexStabilizer G v ↔ g ∈ G ∧ ∀ u : List X, ¬ v <+: u → g u = u := Iff.rfl

/-- Membership in `rigidVertexStabilizer ⊤ v` holds iff `g` fixes every word not having `v`
as a prefix. -/
@[grind =]
theorem mem_rigidVertexStabilizer_top_iff {v : List X} {g : TreeAut X} :
    g ∈ rigidVertexStabilizer (⊤ : Subgroup (TreeAut X)) v ↔
      ∀ u : List X, ¬ v <+: u → g u = u := by
  simp

/-- Every rigid vertex stabilizer $\mathrm{Rist}_G(v)$ fixes $v$ itself:
$\mathrm{Rist}_G(v) \le \mathrm{St}_G(v)$. -/
theorem rigidVertexStabilizer_le_vertexStabilizer (G : Subgroup (TreeAut X)) (v : List X) :
    rigidVertexStabilizer G v ≤ vertexStabilizer G v :=
  fun _ hg ↦ ⟨hg.1, apply_self_of_forall_not_prefix hg.2⟩

/-- Every rigid vertex stabilizer $\mathrm{Rist}_G(v)$ is contained in $G$. -/
theorem rigidVertexStabilizer_le (G : Subgroup (TreeAut X)) (v : List X) :
    rigidVertexStabilizer G v ≤ G := fun _ hg ↦ hg.1

/-- `rigidVertexStabilizer G v` is the intersection of `G` with `rigidVertexStabilizer ⊤ v`. -/
theorem rigidVertexStabilizer_eq_inf_top (G : Subgroup (TreeAut X)) (v : List X) :
    rigidVertexStabilizer G v = G ⊓ rigidVertexStabilizer ⊤ v := by
  ext g; simp

/-- The rigid stabilizer of the root `[]` in `G` is `G` itself. -/
@[simp, grind =]
theorem rigidVertexStabilizer_nil (G : Subgroup (TreeAut X)) :
    rigidVertexStabilizer G [] = G := by
  ext g; simp

/-- Action on `List X` of the canonical rigid lift $\iota_v(h)$, mapping $v w \mapsto v\,h(w)$ and
fixing every word without prefix $v$. -/
noncomputable def rigidLiftFun (v : List X) (h : TreeAut X) (u : List X) : List X :=
  by classical exact if v <+: u then v ++ h (u.drop v.length) else u

/-- On words with prefix `v`, `rigidLiftFun v h` applies `h` to the suffix. -/
theorem rigidLiftFun_append (v : List X) (h : TreeAut X) (w : List X) :
    rigidLiftFun v h (v ++ w) = v ++ h w := by
  classical
  simp only [rigidLiftFun, List.prefix_append, ↓reduceIte, List.drop_left]

/-- Outside the subtree below `v`, `rigidLiftFun v h` acts as the identity. -/
theorem rigidLiftFun_of_not_prefix {v u : List X} (hu : ¬ v <+: u) (h : TreeAut X) :
    rigidLiftFun v h u = u := by
  classical
  simp only [rigidLiftFun, hu, ↓reduceIte]

/-- Lifting the identity automorphism yields the identity map on `List X`. -/
theorem rigidLiftFun_one (v : List X) (u : List X) :
    rigidLiftFun v (1 : TreeAut X) u = u := by
  by_cases hv : v <+: u
  · obtain ⟨w, rfl⟩ := hv
    rw [rigidLiftFun_append, one_apply]
  · exact rigidLiftFun_of_not_prefix hv 1

/-- `rigidLiftFun v` preserves group multiplication as function composition. -/
theorem rigidLiftFun_mul (v : List X) (h₁ h₂ : TreeAut X) (u : List X) :
    rigidLiftFun v (h₁ * h₂) u = rigidLiftFun v h₁ (rigidLiftFun v h₂ u) := by
  by_cases hv : v <+: u
  · obtain ⟨w, rfl⟩ := hv
    rw [rigidLiftFun_append, rigidLiftFun_append, rigidLiftFun_append, mul_apply]
  · rw [rigidLiftFun_of_not_prefix hv, rigidLiftFun_of_not_prefix hv,
      rigidLiftFun_of_not_prefix hv]

/-- `rigidLiftFun v h` preserves word length. -/
theorem length_rigidLiftFun (v : List X) (h : TreeAut X) (u : List X) :
    (rigidLiftFun v h u).length = u.length := by
  by_cases hv : v <+: u
  · obtain ⟨w, rfl⟩ := hv
    rw [rigidLiftFun_append, List.length_append, List.length_append, h.length_apply]
  · rw [rigidLiftFun_of_not_prefix hv]

/-- `rigidLiftFun v h` preserves the prefix relation on `List X`. -/
theorem isPrefix_rigidLiftFun (v : List X) (h : TreeAut X) {u₁ u₂ : List X} (hu : u₁ <+: u₂) :
    rigidLiftFun v h u₁ <+: rigidLiftFun v h u₂ := by
  by_cases hv₁ : v <+: u₁
  · obtain ⟨w₁, rfl⟩ := hv₁
    obtain ⟨t, rfl⟩ := hu
    rw [List.append_assoc, rigidLiftFun_append, rigidLiftFun_append]
    obtain ⟨s, hs⟩ := h.isPrefix_apply (List.prefix_append w₁ t)
    exact ⟨s, by rw [← hs, List.append_assoc]⟩
  · by_cases hv₂ : v <+: u₂
    · obtain ⟨w₂, rfl⟩ := hv₂
      rw [rigidLiftFun_of_not_prefix hv₁, rigidLiftFun_append]
      have hlen : u₁.length ≤ v.length := by
        by_contra hlt
        apply hv₁
        rw [List.prefix_iff_eq_take] at hu ⊢
        rw [hu, List.take_take, Nat.min_eq_left (by omega),
          List.take_append_of_le_length le_rfl, List.take_length]
      have hu₁_pref_v : u₁ <+: v := by
        rw [List.prefix_iff_eq_take] at hu ⊢
        exact hu.trans (List.take_append_of_le_length hlen)
      exact hu₁_pref_v.trans (List.prefix_append v (h w₂))
    · rw [rigidLiftFun_of_not_prefix hv₁, rigidLiftFun_of_not_prefix hv₂]
      exact hu

/-- Underlying permutation of `List X` induced by the canonical rigid lift $\iota_v(h)$. -/
noncomputable def rigidLiftPerm (v : List X) (h : TreeAut X) : Equiv.Perm (List X) where
  toFun := rigidLiftFun v h
  invFun := rigidLiftFun v h⁻¹
  left_inv u := by rw [← rigidLiftFun_mul, inv_mul_cancel, rigidLiftFun_one]
  right_inv u := by rw [← rigidLiftFun_mul, mul_inv_cancel, rigidLiftFun_one]

/-- Canonical rigid lift homomorphism $\iota_v : \mathrm{Aut}(X^*) \to \mathrm{Aut}(X^*)$ sending
$h \in \mathrm{Aut}(X^*)$ to the automorphism mapping $v w \mapsto v\,h(w)$ and fixing every
$u \in X^*$ with $v \not\le_{\mathrm{pref}} u$. -/
noncomputable def rigidLift (v : List X) : TreeAut X →* TreeAut X where
  toFun h := ⟨rigidLiftPerm v h, length_rigidLiftFun v h,
    fun {_ _} hu ↦ isPrefix_rigidLiftFun v h hu⟩
  map_one' := ext (rigidLiftFun_one v)
  map_mul' h₁ h₂ := ext (rigidLiftFun_mul v h₁ h₂)

/-- `rigidLift v h` acts on `v ++ w` by `v ++ h w`. -/
@[grind =]
theorem rigidLift_apply_append (v : List X) (h : TreeAut X) (w : List X) :
    rigidLift v h (v ++ w) = v ++ h w :=
  rigidLiftFun_append v h w

/-- `rigidLift v h` fixes the vertex `v`. -/
@[simp, grind =]
theorem rigidLift_apply_self (v : List X) (h : TreeAut X) : rigidLift v h v = v := by
  simpa using rigidLift_apply_append v h []

/-- `rigidLift v h` fixes every word `u` not having `v` as a prefix. -/
theorem rigidLift_apply_of_not_prefix {v u : List X} (hu : ¬ v <+: u) (h : TreeAut X) :
    rigidLift v h u = u :=
  rigidLiftFun_of_not_prefix hu h

/-- Section recovery identity $\iota_v(h)|_v = h$ for `TreeAut.rigidLift`. -/
@[simp, grind =]
theorem restrict_rigidLift_self (v : List X) (h : TreeAut X) :
    (rigidLift v h).restrict v = h :=
  ((eq_restrict_iff (rigidLift v h) v).mpr fun w ↦ by
    rw [rigidLift_apply_append, rigidLift_apply_self]).symm

/-- For every word $v \in X^*$, the canonical rigid lift $\iota_v$ is injective. -/
theorem rigidLift_injective (v : List X) : Function.Injective (rigidLift (X := X) v) :=
  fun _ _ heq ↦ by simpa using congrArg (fun f : TreeAut X ↦ f.restrict v) heq

/-- At the root word $[]$, the rigid lift $\iota_{\emptyset}$ is the identity homomorphism. -/
@[simp, grind =]
theorem rigidLift_nil : rigidLift ([] : List X) = MonoidHom.id (TreeAut X) :=
  MonoidHom.ext fun h ↦ ext fun w ↦ by simpa using rigidLift_apply_append [] h w

/-- Functoriality of rigid lifts along word concatenation:
$\iota_{u v} = \iota_u \circ \iota_v$. -/
theorem rigidLift_append (u v : List X) :
    rigidLift (u ++ v) = (rigidLift u).comp (rigidLift v) := by
  refine MonoidHom.ext fun h ↦ ext fun z ↦ ?_
  by_cases hu : u <+: z
  · obtain ⟨t, rfl⟩ := hu
    by_cases hv : v <+: t
    · obtain ⟨w, rfl⟩ := hv
      rw [MonoidHom.comp_apply, ← List.append_assoc, rigidLift_apply_append, List.append_assoc,
        List.append_assoc, rigidLift_apply_append, rigidLift_apply_append]
    · have huv : ¬ u ++ v <+: u ++ t := fun hp ↦ hv <| by
        obtain ⟨s, hs⟩ := hp
        rw [List.append_assoc] at hs
        exact ⟨s, List.append_cancel_left hs⟩
      rw [rigidLift_apply_of_not_prefix huv, MonoidHom.comp_apply, rigidLift_apply_append,
        rigidLift_apply_of_not_prefix hv]
  · have huv : ¬ u ++ v <+: z := fun hp ↦ hu ((List.prefix_append u v).trans hp)
    rw [rigidLift_apply_of_not_prefix huv, MonoidHom.comp_apply,
      rigidLift_apply_of_not_prefix hu]

/-- Iterated rigid lift along `u ++ v` equals `rigidLift u (rigidLift v h)`. -/
@[simp, grind =]
theorem rigidLift_append_apply (u v : List X) (h : TreeAut X) :
    rigidLift (u ++ v) h = rigidLift u (rigidLift v h) :=
  DFunLike.congr_fun (rigidLift_append u v) h

/-- Every rigid lift $\iota_v(h)$ belongs to $\mathrm{Rist}_{\mathrm{Aut}(X^*)}(v)$. -/
theorem rigidLift_mem_rigidVertexStabilizer_top (v : List X) (h : TreeAut X) :
    rigidLift v h ∈ rigidVertexStabilizer ⊤ v :=
  ⟨Subgroup.mem_top _, fun _ hu ↦ rigidLift_apply_of_not_prefix hu h⟩

/-- Reconstruction of any $g \in \mathrm{Rist}_{\mathrm{Aut}(X^*)}(v)$ from its section $g|_v$:
$g = \iota_v(g|_v)$. -/
theorem eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top {v : List X} {g : TreeAut X}
    (hg : g ∈ rigidVertexStabilizer ⊤ v) : g = rigidLift v (g.restrict v) := by
  have hgv : g v = v := (rigidVertexStabilizer_le_vertexStabilizer ⊤ v hg).2
  ext1 u
  by_cases hv : v <+: u
  · obtain ⟨w, rfl⟩ := hv
    rw [apply_append, hgv, rigidLift_apply_append]
  · rw [hg.2 u hv, rigidLift_apply_of_not_prefix hv]

/-- The image of $\iota_v : \mathrm{Aut}(X^*) \to \mathrm{Aut}(X^*)$ is the full rigid vertex
stabilizer $\mathrm{Rist}_{\mathrm{Aut}(X^*)}(v)$. -/
@[simp, grind =]
theorem range_rigidLift (v : List X) :
    (rigidLift v).range = rigidVertexStabilizer (⊤ : Subgroup (TreeAut X)) v := by
  ext g
  refine ⟨?_, fun hg ↦
    ⟨g.restrict v, (eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top hg).symm⟩⟩
  rintro ⟨h, rfl⟩
  exact rigidLift_mem_rigidVertexStabilizer_top v h

/-- Rigid section subgroup $S_G(v) := \{g|_v \mid g \in \mathrm{Rist}_G(v)\} \le \mathrm{Aut}(X^*)$
of $G$ at a vertex $v \in X^*$. -/
def rigidSectionSubgroup (G : Subgroup (TreeAut X)) (v : List X) : Subgroup (TreeAut X) :=
  ((vertexStabilizerRestrictHom v).comp
    (Subgroup.inclusion
      ((rigidVertexStabilizer_le_vertexStabilizer G v).trans
        (vertexStabilizer_mono le_top v)))).range

/-- Membership characterization for `rigidSectionSubgroup G v`. -/
@[simp, grind =]
theorem mem_rigidSectionSubgroup_iff {G : Subgroup (TreeAut X)} {v : List X} {h : TreeAut X} :
    h ∈ rigidSectionSubgroup G v ↔ ∃ g ∈ rigidVertexStabilizer G v, g.restrict v = h :=
  ⟨fun ⟨⟨g, hg⟩, hgh⟩ ↦ ⟨g, hg, hgh⟩, fun ⟨g, hg, hgh⟩ ↦ ⟨⟨g, hg⟩, hgh⟩⟩

/-- Identification $S_G(v) = \iota_v^{-1}(G)$ between the rigid section subgroup and the preimage
of $G$ along `TreeAut.rigidLift`. -/
theorem rigidSectionSubgroup_eq_comap (G : Subgroup (TreeAut X)) (v : List X) :
    rigidSectionSubgroup G v = G.comap (rigidLift v) := by
  ext h
  rw [mem_rigidSectionSubgroup_iff, Subgroup.mem_comap]
  refine ⟨?_, fun hh ↦ ⟨rigidLift v h, ⟨hh, fun _ hu ↦ rigidLift_apply_of_not_prefix hu h⟩,
    restrict_rigidLift_self v h⟩⟩
  rintro ⟨g, hg, rfl⟩
  have hge : g = rigidLift v (g.restrict v) :=
    eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top ⟨Subgroup.mem_top g, hg.2⟩
  exact hge ▸ hg.1

/-- Canonical group isomorphism $\mathrm{Rist}_G(v) \xrightarrow{\sim} S_G(v)$ given by taking the
vertex section $g \mapsto g|_v$, with inverse $h \mapsto \iota_v(h)$. -/
noncomputable def rigidVertexStabilizerMulEquiv (G : Subgroup (TreeAut X)) (v : List X) :
    rigidVertexStabilizer G v ≃* rigidSectionSubgroup G v where
  toFun g := ⟨g.val.restrict v, mem_rigidSectionSubgroup_iff.mpr ⟨g.val, g.property, rfl⟩⟩
  invFun h := ⟨rigidLift v h.val,
    Subgroup.mem_comap.mp ((SetLike.ext_iff.mp
        (rigidSectionSubgroup_eq_comap G v) h.val).mp h.property),
    fun _ hu ↦ rigidLift_apply_of_not_prefix hu h.val⟩
  left_inv g := Subtype.ext
    (eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top ⟨Subgroup.mem_top _, g.property.2⟩).symm
  right_inv h := Subtype.ext (restrict_rigidLift_self v h.val)
  map_mul' g₁ g₂ := Subtype.ext <| by
    have hg₂ : g₂.val v = v := (rigidVertexStabilizer_le_vertexStabilizer G v g₂.property).2
    change (g₁.val * g₂.val).restrict v = g₁.val.restrict v * g₂.val.restrict v
    rw [restrict_mul, hg₂]

/-- Forward evaluation of `rigidVertexStabilizerMulEquiv G v` takes the section at `v`. -/
@[simp, grind =]
theorem rigidVertexStabilizerMulEquiv_apply_coe (G : Subgroup (TreeAut X)) (v : List X)
    (g : rigidVertexStabilizer G v) :
    ((rigidVertexStabilizerMulEquiv G v g : rigidSectionSubgroup G v) : TreeAut X) =
      g.val.restrict v := rfl

/-- Inverse evaluation of `rigidVertexStabilizerMulEquiv G v` applies `rigidLift v`. -/
@[simp, grind =]
theorem rigidVertexStabilizerMulEquiv_symm_apply_coe (G : Subgroup (TreeAut X)) (v : List X)
    (h : rigidSectionSubgroup G v) :
    ((rigidVertexStabilizerMulEquiv G v).symm h : TreeAut X) = rigidLift v h.val := rfl

private theorem not_both_prefix_of_incomparable {v w z : List X} (hvw : ¬ v <+: w)
    (hwv : ¬ w <+: v) (hvz : v <+: z) (hwz : w <+: z) : False := by
  rw [List.prefix_iff_eq_take] at hvz hwz
  rcases le_total v.length w.length with hle | hle
  · apply hvw
    rw [List.prefix_iff_eq_take, hwz, List.take_take, Nat.min_eq_left hle, ← hvz]
  · apply hwv
    rw [List.prefix_iff_eq_take, hvz, List.take_take, Nat.min_eq_left hle, ← hwz]

/-- Disjoint-subtree commutativity: if $v, w \in X^*$ are prefix-incomparable
($v \not\le_{\mathrm{pref}} w$ and $w \not\le_{\mathrm{pref}} v$), then every element of
$\mathrm{Rist}_G(v)$ commutes with every element of $\mathrm{Rist}_H(w)$. -/
theorem commute_of_mem_rigidVertexStabilizer_of_incomparable {G H : Subgroup (TreeAut X)}
    {v w : List X} (hvw : ¬ v <+: w) (hwv : ¬ w <+: v) {g h : TreeAut X}
    (hg : g ∈ rigidVertexStabilizer G v) (hh : h ∈ rigidVertexStabilizer H w) :
    Commute g h := by
  have hgv : g v = v := (rigidVertexStabilizer_le_vertexStabilizer G v hg).2
  have hhw : h w = w := (rigidVertexStabilizer_le_vertexStabilizer H w hh).2
  rw [commute_iff_eq]
  ext1 z
  by_cases hvz : v <+: z
  · have hwz : ¬ w <+: z := fun hw ↦ not_both_prefix_of_incomparable hvw hwv hvz hw
    have hvgz : v <+: g z := hgv ▸ g.isPrefix_apply hvz
    have hwgz : ¬ w <+: g z := fun hw ↦ not_both_prefix_of_incomparable hvw hwv hvgz hw
    rw [mul_apply, mul_apply, hh.2 z hwz, hh.2 (g z) hwgz]
  · by_cases hwz : w <+: z
    · have hwhz : w <+: h z := hhw ▸ h.isPrefix_apply hwz
      have hvhz : ¬ v <+: h z := fun hv ↦ not_both_prefix_of_incomparable hvw hwv hv hwhz
      rw [mul_apply, mul_apply, hg.2 (h z) hvhz, hg.2 z hvz]
    · rw [mul_apply, mul_apply, hh.2 z hwz, hg.2 z hvz, hh.2 z hwz]

end RigidStabilizers

end TreeAut
