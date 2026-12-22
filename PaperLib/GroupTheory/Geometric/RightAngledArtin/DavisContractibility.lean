module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubes
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCollapse
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.Topology.CWComplex.Classical.CWType
import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
import TauCeti.Topology.Homotopy.Path

/-!
# Contractibility of the Davis Complex and Cubical Balls

For a finite simple graph `Γ : SimpleGraph V`, this module proves contractibility of the
geometric realization `|D_Γ|` of the Davis complex, its cubical `r`-balls `davisCubicalBall w₀ r`,
and its cubical `2`-neighborhoods `davisTwoNeighborhood w₀`.

## Main declarations

- `SimpleGraph.contractibleSpace_realization_davisCubicalBall`
- `SimpleGraph.contractibleSpace_realization_davisTwoNeighborhood`
- `SimpleGraph.contractibleSpace_realization_davisCubes`
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

namespace SimpleGraph

/-! ### Contractibility of Davis cubical balls, 2-neighborhoods, and `D_Γ` -/

section DavisContractibility

variable {V : Type*} (Γ : SimpleGraph V)

private lemma collapsesTo_cornerBoundary_aux :
    ∀ (k : ℕ) {u : Γ.RightAngledCoxeterGroup} {S : Finset V} (hS : Γ.IsClique (S : Set V)),
      S.card ≤ k → S.Nonempty →
      ∀ (m : ℕ) (N : Finset (Finset V)), N.card ≤ m →
        (∀ B ∈ N, B.Nonempty ∧ B ⊂ S) →
        (∀ B ∈ N, ∀ A ⊆ B, A.Nonempty → A ∈ N) →
        PreAbstractSimplicialComplex.CollapsesTo
          (PreAbstractSimplicialComplex.orderPrecomplex
            {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ Γ.davisCube u S hS ∧ u * Γ.racgProd S hS ∉ ρ ∧
              ∀ (B : Finset V) (hB : Γ.IsClique (B : Set V)),
                B ⊆ S → u * Γ.racgProd B hB ∈ ρ → B = ∅ ∨ B ∈ N})
          (PreAbstractSimplicialComplex.point {u}) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro u S hS hSk hSne m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro N hNm hNsub hNdown
      classical
      let σ : Finset Γ.RightAngledCoxeterGroup := Γ.davisCube u S hS
      let y_top : Γ.RightAngledCoxeterGroup := u * Γ.racgProd S hS
      let K_N : PreAbstractSimplicialComplex (Finset Γ.RightAngledCoxeterGroup) :=
        PreAbstractSimplicialComplex.orderPrecomplex
          {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ σ ∧ y_top ∉ ρ ∧
            ∀ (B : Finset V) (hB : Γ.IsClique (B : Set V)),
              B ⊆ S → u * Γ.racgProd B hB ∈ ρ → B = ∅ ∨ B ∈ N}
      by_cases hN : N = ∅
      · subst hN
        have hKpt : K_N = PreAbstractSimplicialComplex.point {u} := by
          refine SetLike.ext fun C ↦ ?_
          rw [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff,
            PreAbstractSimplicialComplex.mem_point]
          refine ⟨fun ⟨hCne, _, hCP⟩ ↦ Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨hCne, fun ρ hρ ↦ ?_⟩, ?_⟩
          · obtain ⟨hρc, hρsub, _, hρN⟩ := hCP ρ hρ
            refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr
              ⟨Γ.nonempty_of_mem_davisCubes hρc, fun x hx ↦ ?_⟩
            have hx_par := (Γ.mem_davisCube_iff hS).mp (hρsub.subset hx)
            obtain ⟨B, hBS, hB, hBx⟩ := exists_finset_prod_of_mem_parabolic Γ hS hx_par
            have hBeq : u * Γ.racgProd B hB = x := by rw [← hBx, mul_inv_cancel_left]
            have hB0 : B = ∅ := (hρN B hB (by simpa using hBS) (hBeq ▸ hx)).elim id
              (fun h ↦ False.elim (Finset.notMem_empty _ h))
            subst hB0
            rw [← hBeq, racgProd_empty, mul_one]
          · rintro rfl
            refine ⟨Finset.singleton_nonempty _, by simp, fun ρ hρ ↦ ?_⟩
            obtain rfl := Finset.mem_singleton.mp hρ
            refine ⟨Γ.singleton_mem_davisCubes u, Finset.ssubset_iff_of_subset
              (Finset.singleton_subset_iff.mpr (Γ.self_mem_davisCube u S hS)) |>.mpr ?_,
              fun hy ↦ ?_, fun B hB _ hBu ↦ ?_⟩
            · obtain ⟨s, hs⟩ := hSne
              refine ⟨u * Γ.racgSimple s, ?_, fun heq ↦ ?_⟩
              · rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
                exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hs
              · have h1 : Γ.racgSimple s = 1 :=
                  mul_left_cancel ((Finset.mem_singleton.mp heq).trans (mul_one u).symm)
                have hlen := Γ.rightAngledCoxeterSystem.length_simple s
                rw [← Γ.racgSimple_def, h1, Γ.rightAngledCoxeterSystem.length_one] at hlen
                omega
            · have hy1 : Γ.racgProd S hS = 1 :=
                mul_left_cancel ((Finset.mem_singleton.mp hy).trans (mul_one u).symm)
              have hlen := Γ.length_racgProd hS
              rw [hy1, Γ.rightAngledCoxeterSystem.length_one] at hlen
              exact hSne.ne_empty (Finset.card_eq_zero.mp hlen.symm)
            · have hB1 : Γ.racgProd B hB = 1 :=
                mul_left_cancel ((Finset.mem_singleton.mp hBu).trans (mul_one u).symm)
              have hlen := Γ.length_racgProd hB
              rw [hB1, Γ.rightAngledCoxeterSystem.length_one] at hlen
              exact Or.inl (Finset.card_eq_zero.mp hlen.symm)
        exact hKpt ▸ PreAbstractSimplicialComplex.CollapsesTo.refl _
      · obtain ⟨B, hBN, hBmax⟩ := Finset.exists_max_image N Finset.card
          (Finset.ne_empty_iff_nonempty.mp hN)
        obtain ⟨hBne, hBss⟩ := hNsub B hBN
        have hB : Γ.IsClique (B : Set V) := Γ.isClique_subset hS hBss.subset
        let y : Γ.RightAngledCoxeterGroup := u * Γ.racgProd B hB
        let σ_B : Finset Γ.RightAngledCoxeterGroup := Γ.davisCube u B hB
        have hσ_B_mem : σ_B ∈ Γ.davisCubes := Γ.davisCube_mem_davisCubes u B hB
        have hσ_B_sub : σ_B ⊂ σ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨(Γ.davisCube_subset_davisCube_iff hB hS).mpr hBss.subset,
              fun heq ↦ hBss.ne (Γ.davisCube_inj_clique hB hS heq)⟩
        have hy_top_not : y_top ∉ σ_B := by
          intro hy
          have hmem := (Γ.mem_davisCube_iff hB).mp hy
          rw [inv_mul_cancel_left] at hmem
          obtain ⟨T, hTB, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hB hmem
          have hST : S = T := Γ.racgProd_inj hS hT hTeq
          exact hBss.ne (Finset.Subset.antisymm hBss.subset (hST ▸ (by simpa using hTB)))
        have hσ_B_P : ∀ (A : Finset V) (hA : Γ.IsClique (A : Set V)),
            A ⊆ S → u * Γ.racgProd A hA ∈ σ_B → A = ∅ ∨ A ∈ N := by
          intro A hA _ hAu
          have hmem := (Γ.mem_davisCube_iff hB).mp hAu
          rw [inv_mul_cancel_left] at hmem
          obtain ⟨T, hTB, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hB hmem
          have hAT : A = T := Γ.racgProd_inj hA hT hTeq
          subst hAT
          rcases Finset.eq_empty_or_nonempty A with rfl | hAne
          · exact Or.inl rfl
          · exact Or.inr (hNdown B hBN A (by simpa using hTB) hAne)
        have hsub_σB : ∀ ρ ∈ {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ σ ∧ y_top ∉ ρ ∧
            ∀ (B' : Finset V) (hB' : Γ.IsClique (B' : Set V)),
              B' ⊆ S → u * Γ.racgProd B' hB' ∈ ρ → B' = ∅ ∨ B' ∈ N},
            y ∈ ρ → ρ ⊆ σ_B := by
          rintro ρ ⟨hρc, hρsub, hρtop, hρN⟩ hyρ
          have hyσB : y ∈ σ_B := by
            rw [Γ.mem_davisCube_iff, inv_mul_cancel_left]
            exact Γ.racgProd_mem_parabolic hB Subset.rfl
          obtain ⟨T, hT, rfl⟩ := Γ.exists_davisCube_eq hρc hyρ
          have hTS : T ⊆ S := by
            have hd := Γ.davisCube_eq_of_mem hS (hρsub.subset hyρ)
            change Γ.davisCube y T hT ⊂ Γ.davisCube u S hS at hρsub
            rw [← hd] at hρsub
            exact (Γ.davisCube_subset_davisCube_iff hT hS).mp hρsub.subset
          have hTB : T ⊆ B := by
            intro s hsT
            by_contra hsB
            have hys_mem : y * Γ.racgSimple s ∈ Γ.davisCube y T hT := by
              rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
              exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hsT
            have hBsl : Γ.IsClique ((insert s B : Finset V) : Set V) :=
              Γ.isClique_subset hS (Finset.insert_subset (hTS hsT) hBss.subset)
            have hBs_cl : Γ.IsClique ((B ∪ {s} : Finset V) : Set V) := by
              rw [Finset.coe_union, Finset.coe_singleton, Set.union_singleton, ← Finset.coe_insert]
              exact hBsl
            have hsymm : symmDiff B {s} = insert s B := by
              ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
              exact ⟨fun h ↦ h.elim (fun ⟨hz, _⟩ ↦ Or.inr hz) (fun ⟨hz, _⟩ ↦ Or.inl hz),
                fun h ↦ h.elim (fun hz ↦ Or.inr ⟨hz, hz ▸ hsB⟩)
                  (fun hz ↦ Or.inl ⟨hz, fun h' ↦ hsB (h' ▸ hz)⟩)⟩
            have hys_eq : y * Γ.racgSimple s = u * Γ.racgProd (insert s B) hBsl := by
              rw [show y = u * Γ.racgProd B hB from rfl, mul_assoc, ← Γ.racgProd_singleton s,
                Γ.racgProd_mul_racgProd hB (by simp) hBs_cl]
              exact congrArg _ (Γ.racgProd_congr hsymm _ hBsl)
            rw [hys_eq] at hys_mem
            by_cases hEqS : insert s B = S
            · exact hρtop (by simpa [y_top, Γ.racgProd_congr hEqS hBsl hS] using hys_mem)
            · rcases hρN (insert s B) hBsl (Finset.insert_subset (hTS hsT) hBss.subset) hys_mem with
                he | hin
              · exact (Finset.insert_nonempty s B).ne_empty he
              · have hle := hBmax (insert s B) hin
                rw [Finset.card_insert_of_notMem hsB] at hle
                omega
          have hσB_eq : Γ.davisCube y B hB = σ_B := Γ.davisCube_eq_of_mem hB hyσB
          rw [← hσB_eq, Γ.davisCube_subset_davisCube_iff]
          exact hTB
        have hfin_K : {C : Finset (Finset Γ.RightAngledCoxeterGroup) | C ∈ K_N}.Finite := by
          have hfinP : {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ σ ∧ y_top ∉ ρ ∧
              ∀ (B' : Finset V) (hB' : Γ.IsClique (B' : Set V)),
                B' ⊆ S → u * Γ.racgProd B' hB' ∈ ρ → B' = ∅ ∨ B' ∈ N}.Finite :=
            σ.powerset.finite_toSet.subset fun ρ hρ ↦ Finset.mem_powerset.mpr hρ.2.1.subset
          exact hfinP.toFinset.powerset.finite_toSet.subset fun C hC ↦
            Finset.mem_powerset.mpr fun ρ hρ ↦ hfinP.mem_toFinset.mpr
              ((PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hC).2.2 ρ hρ)
        let D_fin : Finset (Finset Γ.RightAngledCoxeterGroup) :=
          (σ.powerset.filter fun ρ ↦ ρ ∈ Γ.davisCubes ∧ ρ ⊂ σ ∧ y_top ∉ ρ ∧
            (∀ (B' : Finset V) (hB' : Γ.IsClique (B' : Set V)),
              B' ⊆ S → u * Γ.racgProd B' hB' ∈ ρ → B' = ∅ ∨ B' ∈ N) ∧ y ∈ ρ ∧ ρ ≠ σ_B)
        have hstep1 := PreAbstractSimplicialComplex.collapsesTo_deletion_dominated_set
          σ_B D_fin.card D_fin K_N le_rfl (by simp [D_fin]) hfin_K (fun ρ hρD C hCK hρC ↦ by
            have hC' := PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hCK
            have hρmem := Finset.mem_filter.mp hρD
            refine PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mpr
              ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
            · rw [Finset.coe_insert]
              refine hC'.2.1.insert fun τ hτ _ ↦ ?_
              rcases hC'.2.1.total (Finset.mem_coe.mpr hτ) (Finset.mem_coe.mpr hρC) with h | h
              · exact Or.inr (h.trans (hsub_σB ρ ⟨hρmem.2.1, hρmem.2.2.1, hρmem.2.2.2.1,
                  hρmem.2.2.2.2.1⟩ hρmem.2.2.2.2.2.1))
              · exact Or.inr (hsub_σB τ (hC'.2.2 τ hτ) (h hρmem.2.2.2.2.2.1))
            · intro τ hτ
              rcases Finset.mem_insert.mp hτ with rfl | hτC
              · exact ⟨hσ_B_mem, hσ_B_sub, hy_top_not, hσ_B_P⟩
              · exact hC'.2.2 τ hτC)
        let P_er : Set (Finset Γ.RightAngledCoxeterGroup) :=
          {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ σ ∧ y_top ∉ ρ ∧
            ∀ (B' : Finset V) (hB' : Γ.IsClique (B' : Set V)),
              B' ⊆ S → u * Γ.racgProd B' hB' ∈ ρ → B' = ∅ ∨ B' ∈ N.erase B}
        let L_B : PreAbstractSimplicialComplex (Finset Γ.RightAngledCoxeterGroup) :=
          PreAbstractSimplicialComplex.orderPrecomplex
            {τ | τ ∈ Γ.davisCubes ∧ τ ⊂ σ_B ∧ y ∉ τ}
        have hXeq : (⟨{C | C ∈ K_N ∧ ∀ ρ ∈ D_fin, ρ ∉ C},
              fun {_} hC ↦ ⟨K_N.isRelLowerSet_faces.prop_of_mem hC.1, fun _ hsub hne ↦
                ⟨K_N.isRelLowerSet_faces.mem_of_le hC.1 hsub hne,
                  fun ρ hρ hmem ↦ hC.2 ρ hρ (hsub hmem)⟩⟩⟩ :
              PreAbstractSimplicialComplex _) =
            PreAbstractSimplicialComplex.orderPrecomplex P_er ⊔
              PreAbstractSimplicialComplex.joinCone σ_B L_B := by
          refine SetLike.ext fun C ↦ ?_
          change (C ∈ K_N ∧ ∀ ρ ∈ D_fin, ρ ∉ C) ↔
            C ∈ PreAbstractSimplicialComplex.orderPrecomplex P_er ∨
              C ∈ PreAbstractSimplicialComplex.joinCone σ_B L_B
          simp only [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff,
            PreAbstractSimplicialComplex.mem_joinCone_iff]
          constructor
          · rintro ⟨⟨hCne, hCch, hCK⟩, hCD⟩
            by_cases hσC : σ_B ∈ C
            · right
              refine ⟨hCne, ?_⟩
              by_cases hC1 : C = {σ_B}
              · exact Or.inl hC1
              · right
                have hne_er : (C.erase σ_B).Nonempty := by
                  obtain ⟨τ, hτ⟩ := hCne
                  by_cases hτσ : τ = σ_B
                  · subst τ
                    by_contra hem
                    rw [Finset.not_nonempty_iff_eq_empty] at hem
                    apply hC1
                    ext ω
                    exact ⟨fun hω ↦ by
                      by_cases hωσ : ω = σ_B
                      · simp [hωσ]
                      · have := Finset.mem_erase.mpr ⟨hωσ, hω⟩; rw [hem] at this; simp at this,
                      fun hω ↦ (Finset.mem_singleton.mp hω) ▸ hσC⟩
                  · exact ⟨τ, Finset.mem_erase.mpr ⟨hτσ, hτ⟩⟩
                refine ⟨hne_er, hCch.mono (by simp), fun τ hτ ↦ ?_⟩
                obtain ⟨hne, hτC⟩ := Finset.mem_erase.mp hτ
                have hτK := hCK τ hτC
                have hyτ : y ∉ τ := fun hy ↦ hCD τ (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr hτK.2.1.subset, hτK.1, hτK.2.1, hτK.2.2.1,
                    hτK.2.2.2, hy, hne⟩) hτC
                refine ⟨hτK.1, ?_, hyτ⟩
                rcases hCch.total (Finset.mem_coe.mpr hτC) (Finset.mem_coe.mpr hσC) with h | h
                · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩
                · exfalso; apply hne; apply Finset.Subset.antisymm _ h
                  exact hsub_σB τ hτK (h (by
                    rw [Γ.mem_davisCube_iff, inv_mul_cancel_left]
                    exact Γ.racgProd_mem_parabolic hB Subset.rfl))
            · left
              refine ⟨hCne, hCch, fun ρ hρC ↦ ?_⟩
              have hρK := hCK ρ hρC
              have hyρ : y ∉ ρ := fun hy ↦ hCD ρ (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr hρK.2.1.subset, hρK.1, hρK.2.1, hρK.2.2.1,
                  hρK.2.2.2, hy, fun heq ↦ hσC (heq ▸ hρC)⟩) hρC
              refine ⟨hρK.1, hρK.2.1, hρK.2.2.1, fun B' hB' hB'S hB'ρ ↦ ?_⟩
              rcases hρK.2.2.2 B' hB' hB'S hB'ρ with rfl | hB'N
              · exact Or.inl rfl
              · right; refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hB'N⟩
                subst hEq
                exact hyρ (by convert hB'ρ using 2)
          · rintro (⟨hCne, hCch, hCP⟩ | ⟨hCne, rfl | ⟨_, hCch, hCL⟩⟩)
            · refine ⟨⟨hCne, hCch, fun ρ hρ ↦ ?_⟩, fun ρ hρD hρC ↦ ?_⟩
              · have h := hCP ρ hρ
                exact ⟨h.1, h.2.1, h.2.2.1, fun B' hB' hB'S hB'ρ ↦
                  (h.2.2.2 B' hB' hB'S hB'ρ).imp id (fun h' ↦ Finset.erase_subset _ _ h')⟩
              · have h := hCP ρ hρC
                rcases h.2.2.2 B hB hBss.subset (Finset.mem_filter.mp hρD).2.2.2.2.2.1 with
                  h0 | hBmem
                · exact hBne.ne_empty h0
                · exact Finset.notMem_erase B N hBmem
            · exact ⟨⟨Finset.singleton_nonempty _, by simp, fun ρ hρ ↦ by
                obtain rfl := Finset.mem_singleton.mp hρ
                exact ⟨hσ_B_mem, hσ_B_sub, hy_top_not, hσ_B_P⟩⟩,
                fun ρ hρD hρ ↦ (Finset.mem_filter.mp hρD).2.2.2.2.2.2 (Finset.mem_singleton.mp hρ)⟩
            · have hCch' : IsChain (· ⊆ ·) (C : Set (Finset Γ.RightAngledCoxeterGroup)) := by
                intro a ha b hb hab
                by_cases haσ : a = σ_B
                · subst haσ
                  have hb' := hCL b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
                  exact Or.inr hb'.2.1.subset
                · by_cases hbσ : b = σ_B
                  · subst hbσ
                    have ha' := hCL a (Finset.mem_erase.mpr ⟨hab, ha⟩)
                    exact Or.inl ha'.2.1.subset
                  · exact hCch (Finset.mem_erase.mpr ⟨haσ, ha⟩) (Finset.mem_erase.mpr ⟨hbσ, hb⟩) hab
              refine ⟨⟨hCne, hCch', fun ρ hρ ↦ ?_⟩, fun ρ hρD hρC ↦ ?_⟩
              · by_cases hρσ : ρ = σ_B
                · subst hρσ; exact ⟨hσ_B_mem, hσ_B_sub, hy_top_not, hσ_B_P⟩
                · have h := hCL ρ (Finset.mem_erase.mpr ⟨hρσ, hρ⟩)
                  exact ⟨h.1, h.2.1.trans hσ_B_sub, fun hy ↦ hy_top_not (h.2.1.subset hy),
                    fun B' hB' hB'S hB'ρ ↦ hσ_B_P B' hB' hB'S (h.2.1.subset hB'ρ)⟩
              · have hρmem := Finset.mem_filter.mp hρD
                have h := hCL ρ (Finset.mem_erase.mpr ⟨hρmem.2.2.2.2.2.2, hρC⟩)
                exact h.2.2 hρmem.2.2.2.2.2.1
        have hstep2 : PreAbstractSimplicialComplex.CollapsesTo
            (PreAbstractSimplicialComplex.orderPrecomplex P_er ⊔
              PreAbstractSimplicialComplex.joinCone σ_B L_B)
            (PreAbstractSimplicialComplex.orderPrecomplex P_er) := by
          refine PreAbstractSimplicialComplex.collapsesTo_sup_joinCone_point (v := {u})
            (fun C hC hσC ↦ ?_) (fun C hC hσC ↦ ?_) (fun C hC ↦ ?_) ?_
          · have h := (PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hC).2.2 σ_B hσC
            rcases h.2.2.2 B hB hBss.subset (by
                rw [Γ.mem_davisCube_iff, inv_mul_cancel_left]
                exact Γ.racgProd_mem_parabolic hB Subset.rfl) with h0 | hBmem
            · exact hBne.ne_empty h0
            · exact Finset.notMem_erase B N hBmem
          · have h := (PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hC).2.2 σ_B hσC
            exact h.2.1.ne rfl
          · change C ∈ L_B at hC
            change C ∈ PreAbstractSimplicialComplex.orderPrecomplex P_er
            rw [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff] at hC ⊢
            refine ⟨hC.1, hC.2.1, fun τ hτ ↦ ?_⟩
            have h := hC.2.2 τ hτ
            refine ⟨h.1, h.2.1.trans hσ_B_sub, fun hy ↦ hy_top_not (h.2.1.subset hy),
              fun B' hB' hB'S hB'τ ↦ ?_⟩
            rcases hσ_B_P B' hB' hB'S (h.2.1.subset hB'τ) with rfl | hB'N
            · exact Or.inl rfl
            · right; refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hB'N⟩
              subst hEq; exact h.2.2 hB'τ
          · have hBk : B.card < k := (Finset.card_lt_card hBss).trans_le hSk
            have hLB_eq : L_B = PreAbstractSimplicialComplex.orderPrecomplex
                {τ | τ ∈ Γ.davisCubes ∧ τ ⊂ σ_B ∧ y ∉ τ ∧
                  ∀ (A : Finset V) (hA : Γ.IsClique (A : Set V)),
                    A ⊆ B → u * Γ.racgProd A hA ∈ τ → A = ∅ ∨
                      A ∈ (B.powerset.filter fun A ↦ A.Nonempty ∧ A ≠ B)} := by
              refine SetLike.ext fun C ↦ ?_
              simp only [L_B, PreAbstractSimplicialComplex.mem_orderPrecomplex_iff]
              refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun τ _ ↦ ?_
              refine ⟨fun ⟨hτc, hτsub, hyτ⟩ ↦ ⟨hτc, hτsub, hyτ, fun A hA hAB hAτ ↦ ?_⟩,
                fun ⟨hτc, hτsub, hyτ, _⟩ ↦ ⟨hτc, hτsub, hyτ⟩⟩
              rcases Finset.eq_empty_or_nonempty A with rfl | hAne
              · exact Or.inl rfl
              · right; refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAB, hAne, ?_⟩
                rintro rfl; exact hyτ hAτ
            rw [hLB_eq]
            exact ihk B.card hBk hB le_rfl hBne _ _ le_rfl
              (fun A hA ↦ let hAf := Finset.mem_filter.mp hA
                ⟨hAf.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hAf.1, hAf.2.2⟩⟩)
              (fun A hA C hCA hCne ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr
                    (hCA.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)),
                  hCne, fun hCB ↦ (Finset.mem_filter.mp hA).2.2
                    (Finset.Subset.antisymm (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
                      (hCB ▸ hCA))⟩)
        have hstep3 := ihm (N.erase B).card (by have := Finset.card_erase_lt_of_mem hBN; omega)
          (N.erase B) le_rfl (fun A hA ↦ hNsub A (Finset.erase_subset _ _ hA))
          (fun A hA C hCA hCne ↦ Finset.mem_erase.mpr ⟨fun hCB ↦ by
            have hle := hBmax A (Finset.erase_subset _ _ hA)
            have heq : B = A := Finset.eq_of_subset_of_card_le (hCB ▸ hCA) hle
            exact Finset.notMem_erase A N (heq ▸ hA),
            hNdown A (Finset.erase_subset _ _ hA) C hCA hCne⟩)
        exact (hstep1.trans (by rw [hXeq]; exact hstep2)).trans hstep3

private lemma collapsesTo_cornerBoundary {u : Γ.RightAngledCoxeterGroup} {S : Finset V}
    (hS : Γ.IsClique (S : Set V)) (hSne : S.Nonempty) :
    PreAbstractSimplicialComplex.CollapsesTo
      (PreAbstractSimplicialComplex.orderPrecomplex
        {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ Γ.davisCube u S hS ∧ u * Γ.racgProd S hS ∉ ρ})
      (PreAbstractSimplicialComplex.point {u}) := by
  classical
  have heq : PreAbstractSimplicialComplex.orderPrecomplex
      {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ Γ.davisCube u S hS ∧ u * Γ.racgProd S hS ∉ ρ} =
      PreAbstractSimplicialComplex.orderPrecomplex
        {ρ | ρ ∈ Γ.davisCubes ∧ ρ ⊂ Γ.davisCube u S hS ∧ u * Γ.racgProd S hS ∉ ρ ∧
          ∀ (B : Finset V) (hB : Γ.IsClique (B : Set V)),
            B ⊆ S → u * Γ.racgProd B hB ∈ ρ →
              B = ∅ ∨ B ∈ S.powerset.filter fun B ↦ B.Nonempty ∧ B ≠ S} := by
    refine SetLike.ext fun C ↦ ?_
    simp only [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ρ _ ↦ ?_
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun B _ hBS hBρ ↦ ?_⟩,
      fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩
    rcases Finset.eq_empty_or_nonempty B with rfl | hBne
    · exact Or.inl rfl
    · right; refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hBne, ?_⟩
      rintro rfl; exact h3 hBρ
  rw [heq]
  exact Γ.collapsesTo_cornerBoundary_aux S.card hS le_rfl hSne _ _ le_rfl
    (fun B hB ↦ let h := Finset.mem_filter.mp hB
      ⟨h.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp h.1, h.2.2⟩⟩)
    (fun B hB A hAB hAne ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hAB.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)),
        hAne, fun hAS ↦ (Finset.mem_filter.mp hB).2.2
          (Finset.Subset.antisymm (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
            (hAS ▸ hAB))⟩)

private lemma collapsible_davisOrderSubcomplex [Fintype V] {w₀ : Γ.RightAngledCoxeterGroup}
    {P : Set (Finset Γ.RightAngledCoxeterGroup)} (hPfin : P.Finite)
    (hPdav : P ⊆ Γ.davisCubes) (hw₀ : ({w₀} : Finset Γ.RightAngledCoxeterGroup) ∈ P)
    (hPsub : ∀ σ ∈ P, ∀ τ ∈ Γ.davisCubes, τ ⊆ σ → τ ∈ P)
    (hPdesc : ∀ σ ∈ P, ∀ v ∈ σ,
      Γ.davisCube v (Γ.rightDescentFinset (w₀⁻¹ * v))
        (Γ.isClique_rightDescentFinset (w₀⁻¹ * v)) ∈ P) :
    PreAbstractSimplicialComplex.Collapsible
      (PreAbstractSimplicialComplex.orderPrecomplex P) := by
  classical
  let V_P : Finset Γ.RightAngledCoxeterGroup := hPfin.toFinset.biUnion id
  have hsub : ∀ (m : ℕ) (M : Finset Γ.RightAngledCoxeterGroup), M.card ≤ m →
      w₀ ∉ M → M ⊆ V_P →
      (∀ v ∈ M, ∀ x ∈ V_P, x ≠ w₀ →
        Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) <
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * v) → x ∈ M) →
      PreAbstractSimplicialComplex.CollapsesTo
        (PreAbstractSimplicialComplex.orderPrecomplex
          {ρ | ρ ∈ P ∧ ∀ x ∈ ρ, x = w₀ ∨ x ∈ M})
        (PreAbstractSimplicialComplex.point {w₀}) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro M hMm hw₀M hMVP hMdown
      by_cases hM : M = ∅
      · subst hM
        have heq : PreAbstractSimplicialComplex.orderPrecomplex
            {ρ | ρ ∈ P ∧ ∀ x ∈ ρ, x = w₀ ∨ x ∈ (∅ : Finset _)} =
            PreAbstractSimplicialComplex.point {w₀} := by
          refine SetLike.ext fun C ↦ ?_
          rw [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff,
            PreAbstractSimplicialComplex.mem_point]
          refine ⟨fun ⟨hCne, _, hCP⟩ ↦ Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨hCne, fun ρ hρ ↦ ?_⟩, ?_⟩
          · obtain ⟨hρP, hρx⟩ := hCP ρ hρ
            exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
              ⟨Γ.nonempty_of_mem_davisCubes (hPdav hρP), fun x hx ↦
                (hρx x hx).elim id (fun h ↦ False.elim (Finset.notMem_empty _ h))⟩
          · rintro rfl
            exact ⟨Finset.singleton_nonempty _, by simp, fun ρ hρ ↦ by
              obtain rfl := Finset.mem_singleton.mp hρ
              exact ⟨hw₀, fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx)⟩⟩
        rw [heq]
      · obtain ⟨v, hvM, hvmax⟩ := Finset.exists_max_image M
          (fun x ↦ Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x))
          (Finset.ne_empty_iff_nonempty.mp hM)
        have hvw₀ : v ≠ w₀ := fun h ↦ hw₀M (h ▸ hvM)
        have hvV : v ∈ V_P := hMVP hvM
        obtain ⟨σ₀, hσ₀P, hvσ₀⟩ := Finset.mem_biUnion.mp hvV
        have hσ₀P' : σ₀ ∈ P := hPfin.mem_toFinset.mp hσ₀P
        let S : Finset V := Γ.rightDescentFinset (w₀⁻¹ * v)
        have hS : Γ.IsClique (S : Set V) := Γ.isClique_rightDescentFinset (w₀⁻¹ * v)
        have hSne : S.Nonempty := by
          have hne1 : w₀⁻¹ * v ≠ 1 := fun h ↦ hvw₀ (inv_mul_eq_one.mp h).symm
          obtain ⟨s, hs⟩ := Γ.rightAngledCoxeterSystem.exists_rightDescent_of_ne_one hne1
          exact ⟨s, Γ.mem_rightDescentFinset_iff.mpr hs⟩
        let σ_max : Finset Γ.RightAngledCoxeterGroup := Γ.davisCube v S hS
        have hσmax_P : σ_max ∈ P := hPdesc σ₀ hσ₀P' v hvσ₀
        have hσmax_len : ∀ x ∈ σ_max, x ≠ v →
            Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) <
              Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * v) := by
          intro x hx hxv
          have hxpar := (Γ.mem_davisCube_iff hS).mp hx
          obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hxpar
          have hTne : T.Nonempty := by
            rcases Finset.eq_empty_or_nonempty T with rfl | hne
            · exfalso; apply hxv
              rw [racgProd_empty] at hTeq
              exact (inv_mul_eq_one.mp hTeq).symm
            · exact hne
          have hxe : w₀⁻¹ * x = (w₀⁻¹ * v) * Γ.racgProd T hT := by
            rw [← hTeq]; group
          rw [hxe, Γ.length_mul_racgProd_of_subset_rightDescentFinset (by simpa using hTS) hT]
          have hT_pos : 0 < T.card := Finset.card_pos.mpr hTne
          have hTS_card : T.card ≤ S.card := Finset.card_le_card (by simpa using hTS)
          have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
          obtain ⟨_, _, hlen⟩ := Γ.eq_minimalCosetRep_mul_racgProd (w₀⁻¹ * v)
          have hS_eq : (Γ.rightDescentFinset (w₀⁻¹ * v)).card = S.card := rfl
          rw [hS_eq] at hlen
          omega
        have hσmax_M : ∀ x ∈ σ_max, x = w₀ ∨ x ∈ M := by
          intro x hx
          by_cases hxv : x = v
          · exact Or.inr (hxv ▸ hvM)
          · by_cases hxw₀ : x = w₀
            · exact Or.inl hxw₀
            · exact Or.inr (hMdown v hvM x (Finset.mem_biUnion.mpr
                ⟨σ_max, hPfin.mem_toFinset.mpr hσmax_P, hx⟩) hxw₀ (hσmax_len x hx hxv))
        have hsub_σmax : ∀ ρ ∈ P, (∀ x ∈ ρ, x = w₀ ∨ x ∈ M) → v ∈ ρ → ρ ⊆ σ_max := by
          intro ρ hρP hρM hvρ
          obtain ⟨T, hT, rfl⟩ := Γ.exists_davisCube_eq (hPdav hρP) hvρ
          have hTS : T ⊆ S := by
            intro s hsT
            have hmem : v * Γ.racgSimple s ∈ Γ.davisCube v T hT := by
              rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
              exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hsT
            have hle : Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * (v * Γ.racgSimple s)) ≤
                Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * v) := by
              rcases hρM (v * Γ.racgSimple s) hmem with h | h
              · rw [h, inv_mul_cancel, Γ.rightAngledCoxeterSystem.length_one]; exact Nat.zero_le _
              · exact hvmax _ h
            rw [← mul_assoc, Γ.racgSimple_def] at hle
            rw [Γ.mem_rightDescentFinset_iff, CoxeterSystem.isRightDescent_iff]
            rcases Γ.rightAngledCoxeterSystem.length_mul_simple (w₀⁻¹ * v) s with h | h
            · omega
            · exact h
          exact (Γ.davisCube_subset_davisCube_iff hT hS).mpr hTS
        let K_M := PreAbstractSimplicialComplex.orderPrecomplex
          {ρ | ρ ∈ P ∧ ∀ x ∈ ρ, x = w₀ ∨ x ∈ M}
        have hfin_K : {C : Finset (Finset Γ.RightAngledCoxeterGroup) | C ∈ K_M}.Finite := by
          have hfinP' : ({ρ | ρ ∈ P ∧ ∀ x ∈ ρ, x = w₀ ∨ x ∈ M}).Finite :=
            hPfin.subset fun _ h ↦ h.1
          exact hfinP'.toFinset.powerset.finite_toSet.subset fun C hC ↦
            Finset.mem_powerset.mpr fun ρ hρ ↦ hfinP'.mem_toFinset.mpr
              ((PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hC).2.2 ρ hρ)
        let D_fin : Finset (Finset Γ.RightAngledCoxeterGroup) :=
          hPfin.toFinset.filter fun ρ ↦ (∀ x ∈ ρ, x = w₀ ∨ x ∈ M) ∧ v ∈ ρ ∧ ρ ≠ σ_max
        have hstep1 := PreAbstractSimplicialComplex.collapsesTo_deletion_dominated_set σ_max
          D_fin.card D_fin K_M le_rfl (by simp [D_fin]) hfin_K (fun ρ hρD C hCK hρC ↦ by
            have hC' := PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hCK
            have hρmem := Finset.mem_filter.mp hρD
            refine PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mpr
              ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
            · rw [Finset.coe_insert]
              refine hC'.2.1.insert fun τ hτ _ ↦ ?_
              rcases hC'.2.1.total (Finset.mem_coe.mpr hτ) (Finset.mem_coe.mpr hρC) with h | h
              · exact Or.inr (h.trans (hsub_σmax ρ (hPfin.mem_toFinset.mp hρmem.1)
                  hρmem.2.1 hρmem.2.2.1))
              · exact Or.inr (hsub_σmax τ (hC'.2.2 τ hτ).1 (hC'.2.2 τ hτ).2
                  (h hρmem.2.2.1))
            · intro τ hτ
              rcases Finset.mem_insert.mp hτ with rfl | hτC
              · exact ⟨hσmax_P, hσmax_M⟩
              · exact hC'.2.2 τ hτC)
        let u : Γ.RightAngledCoxeterGroup := v * Γ.racgProd S hS
        have hσmax_u : σ_max = Γ.davisCube u S hS := (Γ.davisCube_self_mul_racgProd hS).symm
        have hu_top : u * Γ.racgProd S hS = v := by
          have hsq : Γ.racgProd S hS * Γ.racgProd S hS = 1 := by
            calc Γ.racgProd S hS * Γ.racgProd S hS
                = Γ.racgProd (symmDiff S S) _ :=
                  Γ.racgProd_mul_racgProd hS hS (by simpa using hS)
              _ = Γ.racgProd ∅ (by simp) := Γ.racgProd_congr (symmDiff_self S) _ (by simp)
              _ = 1 := racgProd_empty _ _
          rw [show u = v * Γ.racgProd S hS from rfl, mul_assoc, hsq, mul_one]
        let K_er := PreAbstractSimplicialComplex.orderPrecomplex
          {ρ | ρ ∈ P ∧ ∀ x ∈ ρ, x = w₀ ∨ x ∈ M.erase v}
        let L_S := PreAbstractSimplicialComplex.orderPrecomplex
          {τ | τ ∈ Γ.davisCubes ∧ τ ⊂ σ_max ∧ v ∉ τ}
        have hXeq : (⟨{C | C ∈ K_M ∧ ∀ ρ ∈ D_fin, ρ ∉ C},
              fun {_} hC ↦ ⟨K_M.isRelLowerSet_faces.prop_of_mem hC.1, fun _ hsub hne ↦
                ⟨K_M.isRelLowerSet_faces.mem_of_le hC.1 hsub hne,
                  fun ρ hρ hmem ↦ hC.2 ρ hρ (hsub hmem)⟩⟩⟩ :
              PreAbstractSimplicialComplex _) =
            K_er ⊔ PreAbstractSimplicialComplex.joinCone σ_max L_S := by
          refine SetLike.ext fun C ↦ ?_
          change (C ∈ K_M ∧ ∀ ρ ∈ D_fin, ρ ∉ C) ↔
            C ∈ K_er ∨ C ∈ PreAbstractSimplicialComplex.joinCone σ_max L_S
          simp only [K_M, K_er, L_S, PreAbstractSimplicialComplex.mem_orderPrecomplex_iff,
            PreAbstractSimplicialComplex.mem_joinCone_iff]
          constructor
          · rintro ⟨⟨hCne, hCch, hCK⟩, hCD⟩
            by_cases hσC : σ_max ∈ C
            · right
              refine ⟨hCne, ?_⟩
              by_cases hC1 : C = {σ_max}
              · exact Or.inl hC1
              · right
                have hne_er : (C.erase σ_max).Nonempty := by
                  obtain ⟨τ, hτ⟩ := hCne
                  by_cases hτσ : τ = σ_max
                  · subst τ
                    by_contra hem
                    rw [Finset.not_nonempty_iff_eq_empty] at hem
                    apply hC1; ext ω
                    exact ⟨fun hω ↦ by
                      by_cases hωσ : ω = σ_max
                      · simp [hωσ]
                      · have := Finset.mem_erase.mpr ⟨hωσ, hω⟩; rw [hem] at this; simp at this,
                      fun hω ↦ (Finset.mem_singleton.mp hω) ▸ hσC⟩
                  · exact ⟨τ, Finset.mem_erase.mpr ⟨hτσ, hτ⟩⟩
                refine ⟨hne_er, hCch.mono (by simp), fun τ hτ ↦ ?_⟩
                obtain ⟨hne, hτC⟩ := Finset.mem_erase.mp hτ
                have hτK := hCK τ hτC
                have hvτ : v ∉ τ := fun hv ↦ hCD τ (Finset.mem_filter.mpr
                  ⟨hPfin.mem_toFinset.mpr hτK.1, hτK.2, hv, hne⟩) hτC
                refine ⟨hPdav hτK.1, ?_, hvτ⟩
                rcases hCch.total (Finset.mem_coe.mpr hτC) (Finset.mem_coe.mpr hσC) with h | h
                · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩
                · exfalso; apply hne; exact Finset.Subset.antisymm
                    (hsub_σmax τ hτK.1 hτK.2 (h (Γ.self_mem_davisCube v S hS))) h
            · left
              refine ⟨hCne, hCch, fun ρ hρC ↦ ?_⟩
              have hρK := hCK ρ hρC
              have hvρ : v ∉ ρ := fun hv ↦ hCD ρ (Finset.mem_filter.mpr
                ⟨hPfin.mem_toFinset.mpr hρK.1, hρK.2, hv, fun heq ↦ hσC (heq ▸ hρC)⟩) hρC
              refine ⟨hρK.1, fun x hx ↦ (hρK.2 x hx).imp id
                (fun hxM ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvρ (hxv ▸ hx), hxM⟩)⟩
          · rintro (⟨hCne, hCch, hCK⟩ | ⟨hCne, rfl | ⟨_, hCch, hCL⟩⟩)
            · refine ⟨⟨hCne, hCch, fun ρ hρ ↦ ?_⟩, fun ρ hρD hρC ↦ ?_⟩
              · have h := hCK ρ hρ
                exact ⟨h.1, fun x hx ↦ (h.2 x hx).imp id (fun hx' ↦ Finset.erase_subset _ _ hx')⟩
              · rcases (hCK ρ hρC).2 v (Finset.mem_filter.mp hρD).2.2.1 with h | h
                · exact hvw₀ h
                · exact Finset.notMem_erase v M h
            · exact ⟨⟨Finset.singleton_nonempty _, by simp, fun ρ hρ ↦ by
                obtain rfl := Finset.mem_singleton.mp hρ
                exact ⟨hσmax_P, hσmax_M⟩⟩,
                fun ρ hρD hρ ↦ (Finset.mem_filter.mp hρD).2.2.2 (Finset.mem_singleton.mp hρ)⟩
            · have hCch' : IsChain (· ⊆ ·) (C : Set (Finset Γ.RightAngledCoxeterGroup)) := by
                intro a ha b hb hab
                by_cases haσ : a = σ_max
                · subst haσ; exact Or.inr (hCL b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).2.1.subset
                · by_cases hbσ : b = σ_max
                  · subst hbσ; exact Or.inl (hCL a (Finset.mem_erase.mpr ⟨hab, ha⟩)).2.1.subset
                  · exact hCch (Finset.mem_erase.mpr ⟨haσ, ha⟩) (Finset.mem_erase.mpr ⟨hbσ, hb⟩) hab
              refine ⟨⟨hCne, hCch', fun ρ hρ ↦ ?_⟩, fun ρ hρD hρC ↦ ?_⟩
              · by_cases hρσ : ρ = σ_max
                · subst hρσ; exact ⟨hσmax_P, hσmax_M⟩
                · have h := hCL ρ (Finset.mem_erase.mpr ⟨hρσ, hρ⟩)
                  exact ⟨hPsub σ_max hσmax_P ρ h.1 h.2.1.subset,
                    fun x hx ↦ hσmax_M x (h.2.1.subset hx)⟩
              · have hρmem := Finset.mem_filter.mp hρD
                exact (hCL ρ (Finset.mem_erase.mpr ⟨hρmem.2.2.2, hρC⟩)).2.2 hρmem.2.2.1
        have hstep2 : PreAbstractSimplicialComplex.CollapsesTo
            (K_er ⊔ PreAbstractSimplicialComplex.joinCone σ_max L_S) K_er := by
          refine PreAbstractSimplicialComplex.collapsesTo_sup_joinCone_point (v := {u})
            (fun C hC hσC ↦ ?_) (fun C hC hσC ↦ ?_) (fun C hC ↦ ?_) ?_
          · have h := (PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hC).2.2 σ_max hσC
            rcases h.2 v (Γ.self_mem_davisCube v S hS) with h' | h'
            · exact hvw₀ h'
            · exact Finset.notMem_erase v M h'
          · exact ((PreAbstractSimplicialComplex.mem_orderPrecomplex_iff.mp hC).2.2 σ_max
              hσC).2.1.ne rfl
          · change C ∈ L_S at hC
            change C ∈ K_er
            rw [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff] at hC ⊢
            refine ⟨hC.1, hC.2.1, fun τ hτ ↦ ?_⟩
            have h := hC.2.2 τ hτ
            refine ⟨hPsub σ_max hσmax_P τ h.1 h.2.1.subset, fun x hx ↦ ?_⟩
            have hxv : x ≠ v := fun hEq ↦ h.2.2 (hEq ▸ hx)
            rcases hσmax_M x (h.2.1.subset hx) with hxw | hxM
            · exact Or.inl hxw
            · exact Or.inr (Finset.mem_erase.mpr ⟨hxv, hxM⟩)
          · have hL_eq : L_S = PreAbstractSimplicialComplex.orderPrecomplex
                {τ | τ ∈ Γ.davisCubes ∧ τ ⊂ Γ.davisCube u S hS ∧ u * Γ.racgProd S hS ∉ τ} := by
              simp only [L_S, ← hσmax_u, hu_top]
            rw [hL_eq]
            exact Γ.collapsesTo_cornerBoundary hS hSne (u := u)
        have hstep3 := ih (M.erase v).card (by have := Finset.card_erase_lt_of_mem hvM; omega)
          (M.erase v) le_rfl (fun h ↦ hw₀M (Finset.erase_subset _ _ h))
          (Finset.Subset.trans (Finset.erase_subset _ _) hMVP)
          (fun x hx z hzV hzw hlt ↦ Finset.mem_erase.mpr ⟨fun hzv ↦ by
            have := hvmax x (Finset.erase_subset _ _ hx)
            rw [hzv] at hlt; omega,
            hMdown x (Finset.erase_subset _ _ hx) z hzV hzw hlt⟩)
        exact (hstep1.trans (by rw [hXeq]; exact hstep2)).trans hstep3
  refine PreAbstractSimplicialComplex.collapsible_iff.mpr ⟨{w₀}, ?_⟩
  have hPeq : PreAbstractSimplicialComplex.orderPrecomplex P =
      PreAbstractSimplicialComplex.orderPrecomplex
        {ρ | ρ ∈ P ∧ ∀ x ∈ ρ, x = w₀ ∨ x ∈ V_P.erase w₀} := by
    refine SetLike.ext fun C ↦ ?_
    simp only [PreAbstractSimplicialComplex.mem_orderPrecomplex_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ρ _ ↦ ?_
    refine ⟨fun hρ ↦ ⟨hρ, fun x hx ↦ ?_⟩, fun h ↦ h.1⟩
    by_cases hxw : x = w₀
    · exact Or.inl hxw
    · exact Or.inr (Finset.mem_erase.mpr ⟨hxw, Finset.mem_biUnion.mpr
        ⟨ρ, hPfin.mem_toFinset.mpr hρ, hx⟩⟩)
  rw [hPeq]
  exact hsub (V_P.erase w₀).card (V_P.erase w₀) le_rfl (Finset.notMem_erase _ _)
    (Finset.erase_subset _ _) (fun _ _ x hxV hxw _ ↦ Finset.mem_erase.mpr ⟨hxw, hxV⟩)

/-- The geometric realization of every cubical `r`-ball in `D_Γ` is contractible. -/
theorem contractibleSpace_realization_davisCubicalBall [Finite V]
    (w₀ : Γ.RightAngledCoxeterGroup) (r : ℕ) :
    ContractibleSpace (AbstractSimplicialComplex.Realization
      (AbstractSimplicialComplex.orderComplex
        {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubicalBall w₀ r})) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  refine PreAbstractSimplicialComplex.Collapsible.contractibleSpace_realization ?_
  rw [← PreAbstractSimplicialComplex.Collapsible.map_iff_of_injective Subtype.val
    Subtype.val_injective, PreAbstractSimplicialComplex.orderPrecomplex_eq_map]
  refine Γ.collapsible_davisOrderSubcomplex (Γ.finite_davisCubicalBall w₀ r)
    (fun _ h ↦ h.1)
    ⟨Γ.singleton_mem_davisCubes w₀, fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw, inv_mul_cancel, Γ.rightAngledCoxeterSystem.length_one]
      exact Nat.zero_le r⟩
    (fun σ hσ τ hτ hsub ↦ ⟨hτ, fun w hw ↦ hσ.2 w (hsub hw)⟩)
    (fun σ hσ v hv ↦ ⟨Γ.davisCube_mem_davisCubes _ _ _, fun x hx ↦ ?_⟩)
  have hxpar := (Γ.mem_davisCube_iff (Γ.isClique_rightDescentFinset (w₀⁻¹ * v))).mp hx
  obtain ⟨T, hTS, hT, hTeq⟩ :=
    exists_finset_prod_of_mem_parabolic Γ (Γ.isClique_rightDescentFinset (w₀⁻¹ * v)) hxpar
  have hxe : w₀⁻¹ * x = (w₀⁻¹ * v) * Γ.racgProd T hT := by rw [← hTeq]; group
  rw [hxe, Γ.length_mul_racgProd_of_subset_rightDescentFinset (by simpa using hTS) hT]
  exact (Nat.sub_le _ _).trans (hσ.2 v hv)

/-- The geometric realization of every cubical `2`-neighborhood in `D_Γ` is contractible. -/
theorem contractibleSpace_realization_davisTwoNeighborhood [Finite V]
    (w₀ : Γ.RightAngledCoxeterGroup) :
    ContractibleSpace (AbstractSimplicialComplex.Realization
      (AbstractSimplicialComplex.orderComplex
        {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisTwoNeighborhood w₀})) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  refine PreAbstractSimplicialComplex.Collapsible.contractibleSpace_realization ?_
  rw [← PreAbstractSimplicialComplex.Collapsible.map_iff_of_injective Subtype.val
    Subtype.val_injective, PreAbstractSimplicialComplex.orderPrecomplex_eq_map]
  refine Γ.collapsible_davisOrderSubcomplex (Γ.finite_davisTwoNeighborhood w₀)
    (fun _ h ↦ h.1)
    ⟨Γ.singleton_mem_davisCubes w₀, {w₀}, Γ.singleton_mem_davisCubes w₀,
      {w₀}, Γ.singleton_mem_davisCubes w₀, Finset.mem_singleton_self w₀,
      ⟨w₀, by simp⟩, Subset.rfl⟩
    (fun σ hσ τ hτ hsub ↦
      let ⟨_, τ₁, hτ₁, τ₂, hτ₂, hw, hne, hστ₂⟩ := hσ
      ⟨hτ, τ₁, hτ₁, τ₂, hτ₂, hw, hne, hsub.trans hστ₂⟩)
    (fun _ hσ _ hv ↦ Γ.rightDescentCube_mem_davisTwoNeighborhood hσ hv)

private lemma nullhomotopic_to_davisCubes [Finite V] {X : Type*} [TopologicalSpace X]
    (f : C(X, AbstractSimplicialComplex.Realization
      (AbstractSimplicialComplex.orderComplex
        {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes})))
    (hf : IsCompact (Set.range f)) : f.Nullhomotopic := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : DecidableEq {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} :=
    Classical.decEq _
  let K := AbstractSimplicialComplex.orderComplex
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes}
  obtain ⟨U, g, rfl⟩ := K.exists_finite_restrict_factorization f hf
  let r : ℕ := U.sup fun σ ↦ σ.val.sup fun w ↦ Γ.rightAngledCoxeterSystem.length w
  let B := AbstractSimplicialComplex.orderComplex
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubicalBall 1 r}
  have hU_ball : ∀ σ ∈ U, σ.val ∈ Γ.davisCubicalBall 1 r := by
    intro σ hσU
    refine ⟨σ.property, fun w hw ↦ ?_⟩
    rw [inv_one, one_mul]
    exact (Finset.le_sup (f := fun x ↦ Γ.rightAngledCoxeterSystem.length x) hw).trans
      (Finset.le_sup (f := fun τ : {σ // σ ∈ Γ.davisCubes} ↦
        τ.val.sup fun w ↦ Γ.rightAngledCoxeterSystem.length w) hσU)
  let i₁ : PreAbstractSimplicialComplex.SimplicialMap
      (K.restrict (U : Set _)).toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨v.val.val, hU_ball v.val v.property⟩
      map_face' := fun {σ} hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_restrict_iff,
          AbstractSimplicialComplex.mem_orderComplex_iff] at hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_orderComplex_iff]
        refine ⟨(Finset.image_nonempty.mp hσ.1).image _, fun x hx y hy _ ↦ ?_⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact hσ.2.total (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) }
  let i₂ : PreAbstractSimplicialComplex.SimplicialMap
      B.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨v.val, v.property.1⟩
      map_face' := fun {σ} hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_orderComplex_iff] at hσ ⊢
        refine ⟨hσ.1.image _, fun x hx y hy _ ↦ ?_⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact hσ.2.total ha hb }
  have hcomp_map : K.restrictInclusion (U : Set _) = i₂.comp i₁ := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    simp only [AbstractSimplicialComplex.coe_restrictInclusion,
      PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
    rfl
  have hcomp : (K.restrictInclusion (U : Set _)).realizationMap =
      i₂.realizationMap.comp i₁.realizationMap := by
    rw [hcomp_map, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  have := Γ.contractibleSpace_realization_davisCubicalBall 1 r
  rw [hcomp, ContinuousMap.comp_assoc]
  exact ((id_nullhomotopic _).comp_left (i₁.realizationMap.comp g)).comp_right _

/-- **Contractibility of the Davis complex**: for any finite simple graph `Γ`, the geometric
realization `|D_Γ|` is contractible. -/
theorem contractibleSpace_realization_davisCubes [Finite V] :
    ContractibleSpace (AbstractSimplicialComplex.Realization
      (AbstractSimplicialComplex.orderComplex
        {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes})) := by
  classical
  let K := AbstractSimplicialComplex.orderComplex
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes}
  let _ : LinearOrder {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes} :=
    IsWellOrder.linearOrder WellOrderingRel
  let _ := AbstractSimplicialComplex.realizationCWComplex K
  let _ : TauCeti.CWType (AbstractSimplicialComplex.Realization K) :=
    TauCeti.CWType.of_cwComplex_univ _
  have hpc : PathConnectedSpace (AbstractSimplicialComplex.Realization K) := by
    refine ⟨⟨K.vertex ⟨{1}, Γ.singleton_mem_davisCubes 1⟩⟩, fun x y ↦ ?_⟩
    let f : C(Bool, AbstractSimplicialComplex.Realization K) :=
      ⟨fun b ↦ if b then y else x, continuous_of_discreteTopology⟩
    obtain ⟨_, ⟨H⟩⟩ := Γ.nullhomotopic_to_davisCubes f (isCompact_range f.continuous)
    exact ⟨(H.evalAt false).trans (H.evalAt true).symm⟩
  have hsc : SimplyConnectedSpace (AbstractSimplicialComplex.Realization K) := by
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨hpc, fun x γ ↦ ?_⟩
    refine Path.Homotopic.refl_of_forall_mem_of_nullhomotopic
      (Γ.nullhomotopic_to_davisCubes _ ?_) γ Set.mem_range_self
    rw [ContinuousMap.coe_mk, Subtype.range_coe]
    exact isCompact_range γ.continuous
  refine TauCeti.contractibleSpace_of_subsingleton_homotopyGroup
    (K.vertex ⟨{1}, Γ.singleton_mem_davisCubes 1⟩) fun n ↦ ?_
  have h_one : ∀ a : HomotopyGroup (Fin (n + 1)) (AbstractSimplicialComplex.Realization K)
      (K.vertex ⟨{1}, Γ.singleton_mem_davisCubes 1⟩), a = 1 := by
    intro a
    induction a using Quotient.inductionOn with | h p =>
    have hp : IsCompact (Set.range (Subtype.val : Set.range p → _)) := by
      rw [Subtype.range_coe]; exact isCompact_range p.val.continuous
    obtain ⟨g, hg⟩ := one_mem_orbit_of_forall_mem_of_nullhomotopic
      (Γ.nullhomotopic_to_davisCubes _ hp) p Set.mem_range_self
    exact (fundamentalGroup_smul_eq_self g _).symm.trans hg
  exact ⟨fun a b ↦ (h_one a).trans (h_one b).symm⟩

end DavisContractibility

end SimpleGraph
