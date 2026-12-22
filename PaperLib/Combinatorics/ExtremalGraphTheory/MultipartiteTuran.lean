module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Operations

import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteSupersaturation
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Zykov Symmetrization and Chromatic Reduction for Generalized Turán Numbers

Develops Zykov vertex symmetrization on Mathlib's canonical `SimpleGraph.replaceVertex`, the
Győri–Pach–Simonovits theorem for $\mathrm{ex}(n, H, K_k)$, and the Gerbner–Palmer chromatic
reduction when $\chi(F) = k \ge 2$, with odd-cycle corollaries and a $P_4$ sharpness example.

## Main declarations

* `SimpleGraph.replaceVertexHom`, `SimpleGraph.replaceVertexHom_apply`,
  `SimpleGraph.Colorable.replaceVertex`, `SimpleGraph.Free.replaceVertex_top`,
  `SimpleGraph.two_mul_labelledCopyCount_le_replaceVertex_add`,
  `SimpleGraph.two_mul_copyCount_le_replaceVertex_add`.
* `SimpleGraph.exists_isCompleteMultipartite_copyCount_eq_generalizedExtremalNumber`,
  `SimpleGraph.generalizedExtremalNumber_top_eq_sSup_completeMultipartite`,
  `SimpleGraph.Colorable.free_of_lt_chromaticNumber`, `SimpleGraph.copyCount_le_add_card_sdiff`.
* `SimpleGraph.generalizedExtremalNumber_top_le_of_chromaticNumber_eq`,
  `SimpleGraph.eventually_generalizedExtremalNumber_le_add_of_chromaticNumber_eq`,
  `SimpleGraph.generalizedExtremalNumber_chromaticNumber_sub_le_isLittleO`.
* `SimpleGraph.chromaticNumber_cycleGraph_odd`,
  `SimpleGraph.generalizedExtremalNumber_cycleGraph_odd_sub_isLittleO`,
  `SimpleGraph.generalizedExtremalNumber_cycleGraph_five_sub_isLittleO`,
  `SimpleGraph.replaceVertex_copyCount_pathGraph_four_lt`.

## References

* A. A. Zykov, Mat. Sb. **66** (1949), 163–188; E. Győri, J. Pach, and M. Simonovits, Graphs
  Combin. **7** (1991), 31–37; D. Gerbner and C. Palmer, European J. Math. **5** (2019), 1159–1176.
* Dániel Gerbner, *Generalized Turán problems for $K_{2,t}$*, arXiv:2107.10610 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Filter Finset Function
open scoped Asymptotics

namespace SimpleGraph

private lemma labelledCopyCount_eq_card_copy {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype (Copy H G)] :
    G.labelledCopyCount H = Fintype.card (Copy H G) := by
  rw [labelledCopyCount]; congr 1; exact Subsingleton.elim _ _

private lemma card_aut_pos {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) := by
  have : Finite (H ≃g H) :=
    Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
  exact Nat.card_pos

private lemma top_fin_ne_bot {k : ℕ} (hk : 2 ≤ k) : (⊤ : SimpleGraph (Fin k)) ≠ ⊥ := fun h ↦ by
  have hadj : (⊤ : SimpleGraph (Fin k)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [h] at hadj; exact hadj

/-! ### 1. Zykov Symmetrization and Complete-Multipartite Copy Convexity -/

section ReplaceVertexConvexity

variable {V W : Type*} [DecidableEq V]

private lemma replaceVertex_adj_iff (G : SimpleGraph V) (s t x y : V) :
    (G.replaceVertex s t).Adj x y ↔
      G.Adj (if x = t then s else x) (if y = t then s else y) := by
  by_cases hxt : x = t <;> by_cases hyt : y = t
  · subst hxt; subst hyt; simp
  · subst hxt; simp [G.adj_replaceVertex_iff_of_ne_right s hyt, hyt]
  · subst hyt; simp only [hxt, ↓reduceIte]
    rw [adj_comm, G.adj_replaceVertex_iff_of_ne_right s hxt, adj_comm]
  · simp [G.adj_replaceVertex_iff_of_ne s hxt hyt, hxt, hyt]

/-- The vertex retraction mapping $t \mapsto s$ and fixing all other vertices is a graph
homomorphism $G.\mathrm{replaceVertex}\ s\ t \to_g G$. -/
def replaceVertexHom (G : SimpleGraph V) (s t : V) : G.replaceVertex s t →g G :=
  ⟨fun z ↦ if z = t then s else z, fun h ↦ by simpa [replaceVertex_adj_iff] using h⟩

@[simp] theorem replaceVertexHom_apply (G : SimpleGraph V) (s t z : V) :
    replaceVertexHom G s t z = if z = t then s else z := by
  unfold replaceVertexHom; rfl

/-- Single-vertex Zykov symmetrization `G.replaceVertex s t` preserves proper $c$-colorability. -/
theorem Colorable.replaceVertex {G : SimpleGraph V} {c : ℕ} (hc : G.Colorable c) (s t : V) :
    (G.replaceVertex s t).Colorable c :=
  hc.of_hom (replaceVertexHom G s t)

/-- Copy-free formulation of Mathlib's `SimpleGraph.CliqueFree.replaceVertex` for $K_k$. -/
theorem Free.replaceVertex_top {G : SimpleGraph V} {k : ℕ}
    (hf : (⊤ : SimpleGraph (Fin k)).Free G) (s t : V) :
    (⊤ : SimpleGraph (Fin k)).Free (G.replaceVertex s t) :=
  cliqueFree_iff_free_top_fin.mp ((cliqueFree_iff_free_top_fin.mpr hf).replaceVertex s t)

private lemma ite_swap_eq_of_ne {u v z : V} (hz : z ≠ u) :
    (if Equiv.swap u v z = u then v else Equiv.swap u v z) = z := by
  by_cases hzv : z = v <;> simp [hzv, hz, Equiv.swap_apply_of_ne_of_ne]

private def copyReplaceOfNotMem {G : SimpleGraph V} {H : SimpleGraph W} {u : V} (v : V)
    {f : Copy H G} (hu : u ∉ Set.range f) : Copy H (G.replaceVertex v u) :=
  Hom.toCopy ⟨f, fun {x y} hxy ↦ by
    simpa [replaceVertex_adj_iff, show f x ≠ u from fun h ↦ hu ⟨x, h⟩,
      show f y ≠ u from fun h ↦ hu ⟨y, h⟩] using f.toHom.map_rel hxy⟩ f.injective

private def copyReplaceSwapOfNotMem {G : SimpleGraph V} {H : SimpleGraph W} {u : V} (v : V)
    {f : Copy H G} (hu : u ∉ Set.range f) : Copy H (G.replaceVertex v u) :=
  Hom.toCopy ⟨fun w ↦ Equiv.swap u v (f w), fun {x y} hxy ↦ by
    rw [replaceVertex_adj_iff, ite_swap_eq_of_ne fun h ↦ hu ⟨x, h⟩,
      ite_swap_eq_of_ne fun h ↦ hu ⟨y, h⟩]
    exact f.toHom.map_rel hxy⟩ ((Equiv.swap u v).injective.comp f.injective)

private def copyReplaceOfMem {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.IsCompleteMultipartite)
    {u v : V} (huv : ¬G.Adj u v) {f : Copy H G} (hv : v ∈ Set.range f) :
    Copy H (G.replaceVertex v u) :=
  Hom.toCopy ⟨f, fun {x y} hxy ↦ by
    obtain ⟨wv, hwv⟩ := hv; rw [replaceVertex_adj_iff]; by_cases hfx : f x = u
    · have hnot : ¬H.Adj x wv := fun h ↦ huv (hfx ▸ hwv ▸ f.toHom.map_rel h)
      have hwvy : H.Adj wv y := by by_contra h; exact hH.trans x wv y hnot h hxy
      simpa [hfx, show f y ≠ u from fun hy ↦ f.injective.ne (H.ne_of_adj hxy) (hfx.trans hy.symm),
        hwv] using f.toHom.map_rel hwvy
    · by_cases hfy : f y = u
      · have hnot : ¬H.Adj wv y := fun h ↦ huv (hfy ▸ hwv ▸ f.toHom.map_rel h).symm
        have hxwv : H.Adj x wv := by by_contra h; exact hH.trans x wv y h hnot hxy
        simpa [hfx, hfy, hwv] using f.toHom.map_rel hxwv
      · simpa [hfx, hfy] using f.toHom.map_rel hxy⟩ f.injective

private lemma range_swap_mem {u v : V} {f : W → V} (hv : v ∈ Set.range f) :
    u ∈ Set.range (fun w ↦ Equiv.swap u v (f w)) := by
  obtain ⟨w, hw⟩ := hv; exact ⟨w, by simp [hw]⟩

private lemma range_swap_notMem {u v : V} {f : W → V} (hu : u ∉ Set.range f) :
    v ∉ Set.range (fun w ↦ Equiv.swap u v (f w)) := by
  rintro ⟨w, hw⟩; exact hu ⟨w, by simpa using congrArg (Equiv.swap u v) hw⟩

/-- **Bidirectional Zykov symmetrization convexity (labelled copies)**: for any finite complete
multipartite graph $H$ and non-adjacent vertices $u, v$ in a finite graph $G$,
$2\, \mathrm{inj}(H, G) \le \mathrm{inj}(H, G_{u \to v}) + \mathrm{inj}(H, G_{v \to u})$. -/
theorem two_mul_labelledCopyCount_le_replaceVertex_add [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsCompleteMultipartite)
    {u v : V} (huv : ¬G.Adj u v) :
    2 * G.labelledCopyCount H ≤ (G.replaceVertex v u).labelledCopyCount H +
      (G.replaceVertex u v).labelledCopyCount H := by
  classical
  have hvu : ¬G.Adj v u := fun h ↦ huv h.symm
  let Φ : Bool × Copy H G → Copy H (G.replaceVertex v u) ⊕ Copy H (G.replaceVertex u v) :=
    fun p ↦ if hu : u ∈ Set.range p.2 then
      if hv : v ∈ Set.range p.2 then
        if p.1 then .inr (copyReplaceOfMem hH hvu hu) else .inl (copyReplaceOfMem hH huv hv)
      else if p.1 then .inr (copyReplaceSwapOfNotMem u hv) else .inr (copyReplaceOfNotMem u hv)
    else if hv : v ∈ Set.range p.2 then
      if p.1 then .inl (copyReplaceSwapOfNotMem v hu) else .inl (copyReplaceOfNotMem v hu)
    else if p.1 then .inr (copyReplaceOfNotMem u hv) else .inl (copyReplaceOfNotMem v hu)
  let Ψ : Copy H (G.replaceVertex v u) ⊕ Copy H (G.replaceVertex u v) → Bool × (W → V)
    | .inl g => if u ∈ Set.range g ∧ v ∉ Set.range g then (true, fun w ↦ Equiv.swap u v (g w))
        else (false, g)
    | .inr g => if u ∉ Set.range g ∧ v ∈ Set.range g then (true, fun w ↦ Equiv.swap v u (g w))
        else if u ∈ Set.range g ∧ v ∉ Set.range g then (false, g) else (true, g)
  have hleft : ∀ p : Bool × Copy H G, Ψ (Φ p) = (p.1, ⇑p.2) := by
    rintro ⟨b, f⟩
    by_cases hu : u ∈ Set.range f <;> by_cases hv : v ∈ Set.range f <;> cases b <;>
      refine Prod.ext ?_ (funext fun w ↦ ?_) <;>
      simp [-Set.mem_range, Φ, Ψ, hu, hv, copyReplaceOfMem, copyReplaceOfNotMem,
        copyReplaceSwapOfNotMem, range_swap_mem, range_swap_notMem]
  have hcard := Fintype.card_le_of_injective Φ fun p₁ p₂ h ↦ by
    have hp := (hleft p₁).symm.trans ((congrArg Ψ h).trans (hleft p₂))
    exact Prod.ext (Prod.mk.inj hp).1 (DFunLike.coe_injective (Prod.mk.inj hp).2)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, ← labelledCopyCount_eq_card_copy,
    ← labelledCopyCount_eq_card_copy, ← labelledCopyCount_eq_card_copy] at hcard
  exact hcard

/-- **Bidirectional Zykov symmetrization convexity (unlabelled copies)**: for any finite complete
multipartite graph $H$ and non-adjacent vertices $u, v$ in a finite graph $G$,
$2\, \mathcal{N}(H, G) \le \mathcal{N}(H, G_{u \to v}) + \mathcal{N}(H, G_{v \to u})$. -/
theorem two_mul_copyCount_le_replaceVertex_add [Fintype V] [Finite W] (G : SimpleGraph V)
    {H : SimpleGraph W} (hH : H.IsCompleteMultipartite) {u v : V} (huv : ¬G.Adj u v) :
    2 * G.copyCount H ≤
      (G.replaceVertex v u).copyCount H + (G.replaceVertex u v).copyCount H := by
  cases nonempty_fintype W
  have hlab := two_mul_labelledCopyCount_le_replaceVertex_add G hH huv
  rw [labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_card_iso_mul_copyCount,
    labelledCopyCount_eq_card_iso_mul_copyCount] at hlab
  exact Nat.le_of_mul_le_mul_left (by linarith : Nat.card (H ≃g H) * (2 * G.copyCount H) ≤
    Nat.card (H ≃g H) * ((G.replaceVertex v u).copyCount H +
      (G.replaceVertex u v).copyCount H)) (card_aut_pos H)

end ReplaceVertexConvexity

/-! ### 2. The Győri–Pach–Simonovits Theorem -/

section GyoriPachSimonovits

private lemma card_image_lt_of_factors {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]
    {f : α → β} {g : α → γ} (hfg : ∀ x y : α, f x = f y → g x = g y)
    {u v : α} (hne : f u ≠ f v) (heq : g u = g v) : #(univ.image g) < #(univ.image f) := by
  classical
  let S : Finset β := (univ.image f).erase (f u)
  let r : β → γ := fun b ↦ if hb : b ∈ univ.image f then g (mem_image.mp hb).choose else g u
  have hsub : univ.image g ⊆ S.image r := fun c hc ↦ by
    obtain ⟨x, -, rfl⟩ := mem_image.mp hc; let y : α := if f x = f u then v else x
    have hy_ne : f y ≠ f u := by by_cases h : f x = f u <;> simp [y, h, hne.symm]
    have hgy : g y = g x := by
      by_cases h : f x = f u
      · simp only [y, h, ↓reduceIte]; rw [← heq, hfg x u h]
      · simp [y, h]
    have hfy : f y ∈ univ.image f := mem_image_of_mem f (mem_univ y)
    refine mem_image.mpr ⟨f y, mem_erase.mpr ⟨hy_ne, hfy⟩, ?_⟩
    simp only [r, hfy, ↓reduceDIte]; rw [hfg _ y (mem_image.mp hfy).choose_spec.2, hgy]
  exact (card_le_card hsub).trans_lt (card_image_le.trans_lt
    (card_erase_lt_of_mem (mem_image_of_mem f (mem_univ u))))

private lemma comap_ite_insert_eq_replaceVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {x v : V} (hvS : v ∉ S) :
    G.comap (fun z ↦ if z ∈ insert x S then v else z) =
      (G.comap (fun z ↦ if z ∈ S then v else z)).replaceVertex v x := by
  ext a b; rw [replaceVertex_adj_iff, comap_adj, comap_adj]
  have h : ∀ z, (if z ∈ insert x S then v else z) =
      if (if z = x then v else z) ∈ S then v else if z = x then v else z := fun z ↦ by
    by_cases hzx : z = x <;> simp [hzx, hvS]
  rw [h a, h b]

/-- **Győri–Pach–Simonovits Theorem (1991)**: for every $n \in \mathbb{N}$, $k \ge 2$, and finite
complete multipartite graph $H$, $\mathrm{ex}(n, H, K_k)$ is attained by a $(k - 1)$-colorable,
$K_k$-free complete multipartite graph on $\mathrm{Fin}\ n$. -/
theorem exists_isCompleteMultipartite_copyCount_eq_generalizedExtremalNumber
    (n : ℕ) {k : ℕ} (hk : 2 ≤ k) {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsCompleteMultipartite) :
    ∃ G : SimpleGraph (Fin n), G.IsCompleteMultipartite ∧ G.Colorable (k - 1) ∧
      (⊤ : SimpleGraph (Fin k)).Free G ∧
      G.copyCount H = generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) := by
  classical
  obtain ⟨G₀, hG₀_free, hG₀_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
    (H := H) ⟨⊥, free_bot (top_fin_ne_bot hk)⟩
  set M : ℕ := generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k))
  let ℱ : Finset (SimpleGraph (Fin n)) :=
    univ.filter fun G ↦ (⊤ : SimpleGraph (Fin k)).Free G ∧ G.copyCount H = M
  obtain ⟨G, hG_mem, hG_min⟩ := ℱ.exists_min_image
    (fun G' : SimpleGraph (Fin n) ↦ #(univ.image fun x ↦ G'.neighborFinset x))
    ⟨G₀, mem_filter.mpr ⟨mem_univ _, hG₀_free, hG₀_eq⟩⟩
  obtain ⟨-, hG_free, hG_eq⟩ := mem_filter.mp hG_mem
  have hG_cm : G.IsCompleteMultipartite := by
    by_contra hnot_cm
    obtain ⟨v, u, w₂, hpath⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite hnot_cm
    have huv : ¬G.Adj u v := fun h ↦ hpath.not_adj_fst h.symm
    have hnbhd_ne : G.neighborFinset u ≠ G.neighborFinset v := fun heq ↦
      hpath.not_adj_snd ((G.mem_neighborFinset _ _).mp (heq ▸ by simpa using hpath.adj))
    let U : Finset (Fin n) := univ.filter fun x ↦ G.neighborFinset x = G.neighborFinset u
    have hvU : v ∉ U := by simp [U, hnbhd_ne.symm]
    have hstep : ∀ S : Finset (Fin n), S ⊆ U → G.comap (fun z ↦ if z ∈ S then v else z) ∈ ℱ := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; convert hG_mem; ext a b; simp
      | @insert x S hxS ih =>
        intro hSU; have hxU : x ∈ U := hSU (mem_insert_self x S)
        have hS_sub : S ⊆ U := (subset_insert x S).trans hSU
        have hvS : v ∉ S := fun hv ↦ hvU (hS_sub hv)
        have hIH := ih hS_sub; set GS := G.comap (fun z ↦ if z ∈ S then v else z)
        obtain ⟨-, hGS_free, hGS_eq⟩ := mem_filter.mp hIH
        have hx_not_v : ¬G.Adj x v := fun hadj ↦
          huv ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hxU).2 ▸ by simpa using hadj))
        have hGS_not_adj : ¬GS.Adj x v := by simp [GS, hxS, hvS, hx_not_v]
        have hfree₁ := hGS_free.replaceVertex_top v x
        have hle₁ := copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n) hfree₁
        have hle₂ := copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n)
          (hGS_free.replaceVertex_top x v)
        have hconv := two_mul_copyCount_le_replaceVertex_add GS hH hGS_not_adj
        have heq₁ : (GS.replaceVertex v x).copyCount H = M := by omega
        rw [comap_ite_insert_eq_replaceVertex G hvS]
        exact mem_filter.mpr ⟨mem_univ _, hfree₁, heq₁⟩
    let GU := G.comap (fun z ↦ if z ∈ U then v else z)
    have hfactors : ∀ x y : Fin n,
        G.neighborFinset x = G.neighborFinset y → GU.neighborFinset x = GU.neighborFinset y := by
      intro x y hxy; have hxU_iff : x ∈ U ↔ y ∈ U := by simp [U, hxy]
      ext w; simp only [mem_neighborFinset, GU, comap_adj]; by_cases hxU : x ∈ U
      · simp [hxU, hxU_iff.mp hxU]
      · simp only [hxU, show y ∉ U from mt hxU_iff.mpr hxU, ↓reduceIte]
        simpa [mem_neighborFinset] using Finset.ext_iff.mp hxy (if w ∈ U then v else w)
    have hGU_uv : GU.neighborFinset u = GU.neighborFinset v := by
      ext w; simp [mem_neighborFinset, GU, show u ∈ U by simp [U], hvU]
    exact not_lt_of_ge (hG_min GU (hstep U Subset.rfl))
      (card_image_lt_of_factors hfactors hnbhd_ne hGU_uv)
  exact ⟨G, hG_cm, hG_cm.colorable_of_cliqueFree (cliqueFree_iff_free_top_fin.mpr hG_free),
    hG_free, hG_eq⟩

/-- Supremum formulation of the Győri–Pach–Simonovits theorem over complete multipartite
$K_k$-free graphs on $\mathrm{Fin}\ n$. -/
theorem generalizedExtremalNumber_top_eq_sSup_completeMultipartite (n : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H.IsCompleteMultipartite) :
    generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) = sSup {m : ℕ |
      ∃ G : SimpleGraph (Fin n),
        G.IsCompleteMultipartite ∧ (⊤ : SimpleGraph (Fin k)).Free G ∧ G.copyCount H = m} := by
  obtain ⟨G, hcm, -, hfree, heq⟩ :=
    exists_isCompleteMultipartite_copyCount_eq_generalizedExtremalNumber n hk hH
  have hbdd : BddAbove {m : ℕ | ∃ G' : SimpleGraph (Fin n),
      G'.IsCompleteMultipartite ∧ (⊤ : SimpleGraph (Fin k)).Free G' ∧ G'.copyCount H = m} :=
    ((Set.finite_range fun G' : SimpleGraph (Fin n) ↦ G'.copyCount H).subset
      (by rintro _ ⟨G', -, -, rfl⟩; exact ⟨G', rfl⟩)).bddAbove
  exact le_antisymm (le_csSup hbdd ⟨G, hcm, hfree, heq⟩)
    (csSup_le ⟨G.copyCount H, ⟨G, hcm, hfree, rfl⟩⟩ fun _ ⟨_, _, hf', hm⟩ ↦
      hm ▸ copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hf')

/-- Any $m$-colorable graph is $F$-free whenever $(m : \mathbb{N}_\infty) < \chi(F)$. -/
theorem Colorable.free_of_lt_chromaticNumber {V U : Type*} {G : SimpleGraph V} {m : ℕ}
    (hc : G.Colorable m) {F : SimpleGraph U} (hχ : (m : ℕ∞) < F.chromaticNumber) :
    F.Free G := fun ⟨f⟩ ↦ not_le_of_gt hχ (hc.of_hom f.toHom).chromaticNumber_le

end GyoriPachSimonovits

/-! ### 3. Edge-Deletion Stability and the Gerbner–Palmer Chromatic Reduction Theorem -/

section GerbnerPalmer

private lemma card_ordered_edge_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    {G' G : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G.Adj] :
    #(univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ ¬G'.Adj e.1 e.2) ≤
      2 * #(G.edgeFinset \ G'.edgeFinset) := by
  let D : Finset (V × V) := univ.filter fun e ↦ G.Adj e.1 e.2 ∧ ¬G'.Adj e.1 e.2
  let φ : V × V → Sym2 V := fun e ↦ s(e.1, e.2)
  have himg : D.image φ ⊆ G.edgeFinset \ G'.edgeFinset := fun z hz ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz; obtain ⟨-, hadj, hnadj⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr hadj, fun h ↦ hnadj (mem_edgeFinset.mp h)⟩
  have hfib : ∀ z ∈ D.image φ, #(D.filter fun e ↦ φ e = z) ≤ 2 := fun z hz ↦ by
    obtain ⟨e₀, -, rfl⟩ := mem_image.mp hz
    refine (card_le_card fun e he ↦ ?_).trans ((card_insert_le e₀ {e₀.swap}).trans (by simp))
    rcases Sym2.eq_iff.mp (mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_insert.mpr (Or.inl (Prod.ext h1 h2))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext h1 h2)))
  calc #D = ∑ z ∈ D.image φ, #(D.filter fun e ↦ φ e = z) := card_eq_sum_card_image φ D
    _ ≤ ∑ _z ∈ D.image φ, 2 := sum_le_sum hfib
    _ = 2 * #(D.image φ) := by simp [mul_comm]
    _ ≤ 2 * #(G.edgeFinset \ G'.edgeFinset) := Nat.mul_le_mul_left 2 (card_le_card himg)

private lemma labelledCopyCount_le_add_card_sdiff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (G' G : SimpleGraph V) [DecidableRel G'.Adj] [DecidableRel G.Adj]
    (H : SimpleGraph W) :
    G.labelledCopyCount H ≤ G'.labelledCopyCount H +
      2 * (Fintype.card W * (Fintype.card W - 1)) * #(G.edgeFinset \ G'.edgeFinset) *
        (Fintype.card V) ^ (Fintype.card W - 2) := by
  classical
  let p : Copy H G → Prop := fun f ↦ ∀ x y : W, H.Adj x y → G'.Adj (f x) (f y)
  have hsplit : G.labelledCopyCount H = #(univ.filter p) + #(univ.filter fun f ↦ ¬p f) := by
    rw [labelledCopyCount_eq_card_copy, ← card_univ]
    exact (card_filter_add_card_filter_not p).symm
  have hgood : #(univ.filter p) ≤ G'.labelledCopyCount H := by
    rw [labelledCopyCount_eq_card_copy, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun f : {f : Copy H G // f ∈ univ.filter p} ↦
        (⟨⟨f.val, fun {x y} hxy ↦
            (mem_filter.mp f.property).2 x y hxy⟩, f.val.injective⟩ : Copy H G'))
      fun _ _ heq ↦ Subtype.ext (Copy.ext fun w ↦ DFunLike.congr_fun heq w)
  let PairsW : Finset (W × W) := univ.filter fun q ↦ q.1 ≠ q.2
  let DiffOrd : Finset (V × V) := univ.filter fun e ↦ G.Adj e.1 e.2 ∧ ¬G'.Adj e.1 e.2
  let S : (W × W) × (V × V) → Finset (Copy H G) :=
    fun qe ↦ univ.filter fun f ↦ f qe.1.1 = qe.2.1 ∧ f qe.1.2 = qe.2.2
  have hbad_sub : (univ.filter fun f ↦ ¬p f) ⊆ (PairsW ×ˢ DiffOrd).biUnion S := fun f hf ↦ by
    have hnp : ¬p f := (mem_filter.mp hf).2
    dsimp only [p] at hnp; push Not at hnp; obtain ⟨x, y, hxy, hnadj⟩ := hnp
    exact mem_biUnion.mpr ⟨((x, y), (f x, f y)),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, H.ne_of_adj hxy⟩,
        mem_filter.mpr ⟨mem_univ _, f.toHom.map_rel hxy, hnadj⟩⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  have hS_le : ∀ qe ∈ PairsW ×ˢ DiffOrd,
      #(S qe) ≤ (Fintype.card V) ^ (Fintype.card W - 2) := fun qe hqe ↦ by
    let T : Finset W := ((univ : Finset W).erase qe.1.1).erase qe.1.2
    have hT : Fintype.card (T → V) = (Fintype.card V) ^ (Fintype.card W - 2) := by
      rw [Fintype.card_fun, Fintype.card_coe, card_erase_of_mem (mem_erase.mpr
        ⟨(mem_filter.mp (mem_product.mp hqe).1).2.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Nat.sub_sub]
    rw [← Fintype.card_coe, ← hT]
    exact Fintype.card_le_of_injective (fun f z ↦ f.val z.val) fun f₁ f₂ heq ↦ Subtype.ext <|
      Copy.ext fun w ↦ by
        by_cases h₁ : w = qe.1.1
        · rw [h₁, (mem_filter.mp f₁.property).2.1, (mem_filter.mp f₂.property).2.1]
        · by_cases h₂ : w = qe.1.2
          · rw [h₂, (mem_filter.mp f₁.property).2.2, (mem_filter.mp f₂.property).2.2]
          · exact congr_fun heq ⟨w, mem_erase.mpr ⟨h₂, mem_erase.mpr ⟨h₁, mem_univ w⟩⟩⟩
  have hPairsW : #PairsW = Fintype.card W * (Fintype.card W - 1) := by
    have hdiag : (univ.filter fun q : W × W ↦ ¬q.1 ≠ q.2) = univ.image fun x : W ↦ (x, x) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (W × W))) fun q ↦ q.1 ≠ q.2
    rw [hdiag, card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, card_univ, card_univ,
      Fintype.card_prod] at hsum
    exact (Nat.eq_sub_of_add_eq hsum).trans (by rw [mul_tsub, mul_one])
  have hbad : #(univ.filter fun f ↦ ¬p f) ≤ 2 * (Fintype.card W * (Fintype.card W - 1)) *
      #(G.edgeFinset \ G'.edgeFinset) * (Fintype.card V) ^ (Fintype.card W - 2) :=
    ((card_le_card hbad_sub).trans card_biUnion_le).trans <| (sum_le_sum hS_le).trans <| by
      rw [sum_const, smul_eq_mul, card_product, hPairsW]
      exact (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ card_ordered_edge_sdiff_le)).trans_eq (by ring)
  rw [hsplit]; exact Nat.add_le_add hgood hbad

/-- **Subgraph copy-count stability under edge differences**: for any finite simple graphs $G, G'$
on $V$ and pattern $H$ on $W$,
$\mathcal{N}(H, G) \le \mathcal{N}(H, G') +
  2 |W|(|W| - 1) |E(G) \setminus E(G')| |V|^{|W| - 2}$. -/
theorem copyCount_le_add_card_sdiff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G' G : SimpleGraph V) [DecidableRel G'.Adj] [DecidableRel G.Adj] (H : SimpleGraph W) :
    G.copyCount H ≤ G'.copyCount H + 2 * (Fintype.card W * (Fintype.card W - 1)) *
      #(G.edgeFinset \ G'.edgeFinset) * (Fintype.card V) ^ (Fintype.card W - 2) := by
  have haut_pos : 1 ≤ Nat.card (H ≃g H) := card_aut_pos H
  have hlab := labelledCopyCount_le_add_card_sdiff G' G H
  rw [labelledCopyCount_eq_card_iso_mul_copyCount,
    labelledCopyCount_eq_card_iso_mul_copyCount] at hlab
  set M := 2 * (Fintype.card W * (Fintype.card W - 1)) * #(G.edgeFinset \ G'.edgeFinset) *
    (Fintype.card V) ^ (Fintype.card W - 2)
  exact Nat.le_of_mul_le_mul_left (hlab.trans ((Nat.add_le_add_left
    (Nat.le_mul_of_pos_left M haut_pos) _).trans_eq (Nat.mul_add _ _ M).symm)) haut_pos

/-- **Gerbner–Palmer Chromatic Reduction Lower Bound**: when $H$ is a finite complete multipartite
graph and $\chi(F) = k \ge 2$, $\mathrm{ex}(n, H, K_k) \le \mathrm{ex}(n, H, F)$ holds for every
$n \in \mathbb{N}$. -/
theorem generalizedExtremalNumber_top_le_of_chromaticNumber_eq (n : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {W U : Type*} [Finite W] {H : SimpleGraph W} (hH : H.IsCompleteMultipartite)
    {F : SimpleGraph U} (hχ : F.chromaticNumber = (k : ℕ∞)) :
    generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) ≤
      generalizedExtremalNumber n H F := by
  obtain ⟨G, -, hcol, -, heq⟩ :=
    exists_isCompleteMultipartite_copyCount_eq_generalizedExtremalNumber n hk hH
  exact heq ▸ copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
    (hcol.free_of_lt_chromaticNumber (hχ ▸ by exact_mod_cast (by omega : k - 1 < k)))

/-- **Gerbner–Palmer Chromatic Reduction Upper Bound (2019)**: for **any** finite pattern graph
$H$ and any finite forbidden graph $F$ with $\chi(F) = k \ge 2$, for every $\varepsilon > 0$ we
eventually have $\mathrm{ex}(n, H, F) \le \mathrm{ex}(n, H, K_k) + \varepsilon n^{|W|}$. -/
theorem eventually_generalizedExtremalNumber_le_add_of_chromaticNumber_eq {k : ℕ} (hk : 2 ≤ k)
    {W U : Type*} [Fintype W] [Finite U] (H : SimpleGraph W) {F : SimpleGraph U}
    (hχ : F.chromaticNumber = (k : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (generalizedExtremalNumber n H F : ℝ) ≤
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) +
        ε * (n : ℝ) ^ Fintype.card W := by
  classical
  cases nonempty_fintype U
  have hF_ne_bot : F ≠ ⊥ := by
    rintro rfl; cases isEmpty_or_nonempty U with
    | inl _ =>
      rw [chromaticNumber_eq_zero_of_isEmpty] at hχ
      exact (by omega : k ≠ 0) (Nat.cast_eq_zero.mp hχ.symm)
    | inr _ =>
      rw [chromaticNumber_bot] at hχ; exact (by omega : k ≠ 1) (by exact_mod_cast hχ.symm)
  set w : ℕ := Fintype.card W
  have hF_col : F.Colorable k := chromaticNumber_le_iff_colorable.mp (by rw [hχ])
  set t : ℕ := max 1 (Fintype.card U)
  have hFK : F ⊑ completeEquipartiteGraph k t :=
    isContained_completeEquipartiteGraph_of_colorable (hF_col.toColoring (by simp)) t fun _ ↦
      (Fintype.card_subtype_le _).trans (le_max_right 1 _)
  let φ : completeEquipartiteGraph k t →g (⊤ : SimpleGraph (Fin k)) :=
    ⟨Prod.fst, fun h ↦ completeEquipartiteGraph_adj.mp h⟩
  set η : ℝ := ε / (2 * (w : ℝ) ^ 2 + 1)
  obtain ⟨δ_rem, hδ_rem_pos, hrem⟩ := graph_removal.{0, 0} (⊤ : SimpleGraph (Fin k))
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ (by positivity : 0 < η)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  set δ : ℝ := min 1 (δ_rem / (k.factorial : ℝ))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos hδ_rem_pos hfac_pos)
  obtain ⟨n₀, hn₀⟩ := exists_copyCount_ge_of_hom_copyCount_ge.{0, 0, 0} φ hδ0 (min_le_left 1 _)
  refine Filter.eventually_atTop.mpr ⟨max 1 n₀, fun n hn ↦ ?_⟩
  obtain ⟨G, hG_free, hG_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
    (H := H) ⟨⊥, free_bot hF_ne_bot⟩
  have hK_zero : G.copyCount (completeEquipartiteGraph k t) = 0 :=
    copyCount_eq_zero.mpr fun hsub ↦ hG_free (hFK.trans hsub)
  have htop_lt : (G.copyCount (⊤ : SimpleGraph (Fin k)) : ℝ) < δ * (n : ℝ) ^ k := by
    by_contra hge; push Not at hge
    have hsuper := hn₀ G (by simpa using (le_max_right 1 n₀).trans hn) (by simpa using hge)
    simp only [hK_zero, Nat.cast_zero, Fintype.card_fin] at hsuper
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_left 1 n₀).trans hn
    have hkt_fac : (0 : ℝ) < ((Fintype.card (Fin k × Fin t)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    linarith [mul_pos (div_pos (pow_pos hδ0 ((max 1 (Fintype.card (Fin k × Fin t))) ^ k))
      (mul_pos zero_lt_two hkt_fac)) (pow_pos hn_pos (Fintype.card (Fin k × Fin t)))]
  have haut_le : (Nat.card ((⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k))) : ℝ) ≤
      (k.factorial : ℝ) := by
    exact_mod_cast (Nat.card_le_card_of_injective RelIso.toEquiv fun _ _ h ↦ by
      ext x; exact congrArg Fin.val (Equiv.congr_fun h x)).trans_eq
      (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin])
  have hlab_le : (G.labelledCopyCount (⊤ : SimpleGraph (Fin k)) : ℝ) ≤
      δ_rem * (Fintype.card (Fin n) : ℝ) ^ Fintype.card (Fin k) := by
    rw [labelledCopyCount_eq_card_iso_mul_copyCount, Nat.cast_mul, Fintype.card_fin,
      Fintype.card_fin]
    calc (Nat.card ((⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k))) : ℝ) *
          (G.copyCount (⊤ : SimpleGraph (Fin k)) : ℝ)
        ≤ ((k.factorial : ℝ) * δ) * (n : ℝ) ^ k := by
          simpa [mul_assoc] using mul_le_mul haut_le htop_lt.le (Nat.cast_nonneg _) hfac_pos.le
      _ ≤ δ_rem * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (min_le_right 1 _) hfac_pos.le).trans_eq
            (mul_div_cancel₀ _ hfac_pos.ne')) (by positivity)
  obtain ⟨G', _, _, hG'_del, hG'_free⟩ := hrem G hlab_le
  rw [Fintype.card_fin] at hG'_del
  have hG'_ex : (G'.copyCount H : ℝ) ≤
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) := by
    exact_mod_cast copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n) hG'_free
  have hstab : (G.copyCount H : ℝ) ≤ (G'.copyCount H : ℝ) + 2 * ((w * (w - 1) : ℕ) : ℝ) *
      (#(G.edgeFinset \ G'.edgeFinset) : ℝ) * (n : ℝ) ^ (w - 2) := by
    have hnat := copyCount_le_add_card_sdiff G' G H
    rw [Fintype.card_fin] at hnat; exact_mod_cast hnat
  have herr : 2 * ((w * (w - 1) : ℕ) : ℝ) * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) *
      (n : ℝ) ^ (w - 2) ≤ ε * (n : ℝ) ^ w := by
    rcases le_or_gt w 1 with hw1 | hw2
    · rw [show w * (w - 1) = 0 by rw [Nat.sub_eq_zero_of_le hw1, mul_zero]]
      simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
    · have hw_le : 2 * ((w * (w - 1) : ℕ) : ℝ) ≤ 2 * (w : ℝ) ^ 2 + 1 := by
        have hw2' : (w * (w - 1) : ℕ) ≤ w ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left w (Nat.sub_le w 1)
        linarith [show ((w * (w - 1) : ℕ) : ℝ) ≤ (w : ℝ) ^ 2 by exact_mod_cast hw2']
      calc 2 * ((w * (w - 1) : ℕ) : ℝ) * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) * (n : ℝ) ^ (w - 2)
          ≤ (2 * (w : ℝ) ^ 2 + 1) * (η * (n : ℝ) ^ 2) * (n : ℝ) ^ (w - 2) := by gcongr
        _ = ((2 * (w : ℝ) ^ 2 + 1) * η) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (w - 2)) := by ring
        _ = ε * (n : ℝ) ^ w := by
            rw [← pow_add, show 2 + (w - 2) = w by omega]
            simp [η, mul_div_cancel₀ _ (by positivity : (2 * (w : ℝ) ^ 2 + 1) ≠ 0)]
  rw [← hG_eq]; linarith

/-- **Gerbner–Palmer Asymptotic Chromatic Reduction Theorem (2019)**: for any finite complete
multipartite graph $H$ and any finite graph $F$ with $\chi(F) = k \ge 2$,
$\mathrm{ex}(n, H, F) - \mathrm{ex}(n, H, K_k) = o(n^{|W|})$ as $n \to \infty$. -/
theorem generalizedExtremalNumber_chromaticNumber_sub_le_isLittleO {k : ℕ} (hk : 2 ≤ k)
    {W U : Type*} [Fintype W] [Finite U] {H : SimpleGraph W} (hH : H.IsCompleteMultipartite)
    {F : SimpleGraph U} (hχ : F.chromaticNumber = (k : ℕ∞)) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n H F : ℝ) -
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Fintype.card W) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_generalizedExtremalNumber_le_add_of_chromaticNumber_eq hk H hχ hc]
    with n hn
  have hle : (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) ≤
      (generalizedExtremalNumber n H F : ℝ) := by
    exact_mod_cast generalizedExtremalNumber_top_le_of_chromaticNumber_eq n hk hH hχ
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hle), Real.norm_of_nonneg (by positivity)]; linarith

end GerbnerPalmer

/-! ### 4. Odd-Cycle Corollaries and Sharpness Examples -/

section Witnesses

/-- Every odd cycle graph $C_{2m + 3}$ has chromatic number $3$. -/
theorem chromaticNumber_cycleGraph_odd (m : ℕ) :
    (cycleGraph (2 * m + 3)).chromaticNumber = 3 := by
  let c : Fin (2 * m + 3) → Fin 3 := fun i ↦
    if i.val = 2 * m + 2 then (2 : Fin 3) else ⟨i.val % 2, by omega⟩
  have hstep : ∀ i : Fin (2 * m + 3), c i ≠ c (i + 1) := fun i hce ↦ by
    have hval := congrArg Fin.val hce
    have hadd : (i + 1).val = (i.val + 1) % (2 * m + 3) := by simp [Fin.val_add]
    by_cases hi1 : i.val = 2 * m + 2
    · have hnext : (i + 1).val = 0 := by rw [hadd, hi1]; simp
      simp [c, hi1, hnext] at hval
    · have hilt : i.val < 2 * m + 3 := i.isLt
      have hnext : (i + 1).val = i.val + 1 := by rw [hadd, Nat.mod_eq_of_lt (by omega)]
      by_cases hi2 : i.val + 1 = 2 * m + 2 <;> simp only [c, hi1, hnext, hi2, ↓reduceIte] at hval
      · change i.val % 2 = 2 at hval; omega
      · change i.val % 2 = (i.val + 1) % 2 at hval; omega
  have hcol3 : (cycleGraph (2 * m + 3)).Colorable 3 := ⟨Coloring.mk c fun {u v} hadj ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact hstep u
    · exact (hstep v).symm⟩
  have hncol2 : ¬(cycleGraph (2 * m + 3)).Colorable 2 := fun hc2 ↦ by
    let C : (cycleGraph (2 * m + 3)).Coloring (Fin 2) := hc2.toColoring (by simp)
    have h1 : ∀ u : Fin (2 * m + 3), (C u).val + (C (u + 1)).val = 1 := fun u ↦ by
      have hne := Fin.val_ne_of_ne (C.valid (TauCeti.cycleGraph_adj_add_one (by omega) u))
      have := (C u).isLt; have := (C (u + 1)).isLt; omega
    have hsum : ∑ u, ((C u).val + (C (u + 1)).val) = 2 * m + 3 := by simp [h1]
    have hshift : ∑ x, (C (x + 1)).val = ∑ x, (C x).val :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * m + 3))) (fun u ↦ (C u).val)
    rw [sum_add_distrib, hshift] at hsum; omega
  change (cycleGraph (2 * m + 3)).chromaticNumber = (2 : ℕ) + 1
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcol3, hncol2⟩

/-- The Gerbner–Palmer bounds for any finite complete multipartite pattern $H$ and any odd cycle
$C_{2m + 3}$ ($\chi(C_{2m + 3}) = 3$). -/
theorem generalizedExtremalNumber_cycleGraph_odd_sub_isLittleO (m : ℕ)
    {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.IsCompleteMultipartite) :
    (∀ n : ℕ, generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin 3)) ≤
      generalizedExtremalNumber n H (cycleGraph (2 * m + 3))) ∧
    (fun n : ℕ ↦ (generalizedExtremalNumber n H (cycleGraph (2 * m + 3)) : ℝ) -
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin 3)) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Fintype.card W) := by
  have hχ : (cycleGraph (2 * m + 3)).chromaticNumber = ((3 : ℕ) : ℕ∞) :=
    chromaticNumber_cycleGraph_odd m
  exact ⟨fun n ↦ generalizedExtremalNumber_top_le_of_chromaticNumber_eq
      (k := 3) n (by omega) hH hχ,
    generalizedExtremalNumber_chromaticNumber_sub_le_isLittleO (k := 3) (by omega) hH hχ⟩

/-- Specialization of `generalizedExtremalNumber_cycleGraph_odd_sub_isLittleO` to complete
bipartite patterns $K_{a, b}$ and the odd cycle $C_5$. -/
theorem generalizedExtremalNumber_cycleGraph_five_sub_isLittleO (a b : ℕ) :
    (∀ n : ℕ, generalizedExtremalNumber n (completeBipartiteGraph (Fin a) (Fin b))
        (⊤ : SimpleGraph (Fin 3)) ≤
      generalizedExtremalNumber n (completeBipartiteGraph (Fin a) (Fin b)) (cycleGraph 5)) ∧
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin a) (Fin b))
        (cycleGraph 5) : ℝ) -
      (generalizedExtremalNumber n (completeBipartiteGraph (Fin a) (Fin b))
        (⊤ : SimpleGraph (Fin 3)) : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (a + b)) := by
  have h := generalizedExtremalNumber_cycleGraph_odd_sub_isLittleO 1
    (IsCompleteMultipartite.completeBipartiteGraph (Fin a) (Fin b))
  exact ⟨h.1, by simpa [Fintype.card_sum, Fintype.card_fin] using h.2⟩

private lemma not_isCompleteMultipartite_pathGraph_four :
    ¬(pathGraph 4).IsCompleteMultipartite := by
  rw [not_isCompleteMultipartite_iff_exists_isPathGraph3Compl]
  exact ⟨3, 0, 1, by decide, by decide, by decide⟩

private lemma free_pathGraph_four_of_star_center {G : SimpleGraph (Fin 4)} (c : Fin 4)
    (hc : ∀ x y : Fin 4, G.Adj x y → x = c ∨ y = c) : (pathGraph 4).Free G := fun ⟨f⟩ ↦ by
  have h01 := hc _ _ (f.toHom.map_rel (by decide : (pathGraph 4).Adj 0 1))
  have h23 := hc _ _ (f.toHom.map_rel (by decide : (pathGraph 4).Adj 2 3))
  rcases h01 with h1 | h1 <;> rcases h23 with h2 | h2 <;>
    exact absurd (f.injective (h1.trans h2.symm)) (by decide)

/-- **Sharpness of `IsCompleteMultipartite` in Zykov copy convexity**: on $P_4$, vertices $0$ and
$3$ are non-adjacent, yet both $(P_4)_{0 \to 3}$ and $(P_4)_{3 \to 0}$ are stars $K_{1, 3}$
containing zero copies of $P_4$, so bidirectional Zykov convexity strictly fails. -/
theorem replaceVertex_copyCount_pathGraph_four_lt :
    ¬(pathGraph 4).IsCompleteMultipartite ∧ ¬(pathGraph 4).Adj 0 3 ∧
      ((pathGraph 4).replaceVertex 3 0).copyCount (pathGraph 4) +
        ((pathGraph 4).replaceVertex 0 3).copyCount (pathGraph 4) <
        2 * (pathGraph 4).copyCount (pathGraph 4) := by
  have hfree₁ : (pathGraph 4).Free ((pathGraph 4).replaceVertex 3 0) :=
    free_pathGraph_four_of_star_center 2 fun x y h ↦ by
      rw [replaceVertex_adj_iff] at h; revert h; fin_cases x <;> fin_cases y <;> decide
  have hfree₂ : (pathGraph 4).Free ((pathGraph 4).replaceVertex 0 3) :=
    free_pathGraph_four_of_star_center 1 fun x y h ↦ by
      rw [replaceVertex_adj_iff] at h; revert h; fin_cases x <;> fin_cases y <;> decide
  have hpos : 0 < (pathGraph 4).copyCount (pathGraph 4) :=
    copyCount_pos.mpr ⟨Copy.id (pathGraph 4)⟩
  refine ⟨not_isCompleteMultipartite_pathGraph_four, by decide, ?_⟩
  rw [copyCount_eq_zero.mpr hfree₁, copyCount_eq_zero.mpr hfree₂]; omega

end Witnesses

end SimpleGraph
