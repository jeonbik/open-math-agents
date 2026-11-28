import H22Encoding
import KernelRupPrefix

open Std.Sat Green14Encoding Green14Replay

theorem h22_trace_7209 (c : Nat → Bool) (sat : h22Formula.eval c = true) :
    c 154 = true → False := by
  have allRows := Array.all_eq_true_iff_forall_mem.mp sat
  apply rup7209 c
  · have unit : [(77, true)] ∈ h22Formula.clauses := by
      simp [h22Formula]
    have ok := allRows _ unit
    intro bad
    simpa [CNF.Clause.eval, bad] using ok
  · have endpoint : [(77, false), (154, false)] ∈ leftEndpointClauses :=
      List.mem_map.mpr ⟨76, by decide, rfl⟩
    have member : [(77, false), (154, false)] ∈ h22Formula.clauses := by
      simp [h22Formula, endpoint]
    have ok := allRows _ member
    intro bad1 bad2
    simpa [CNF.Clause.eval, bad1, bad2] using ok

#print axioms h22_trace_7209
-- Remaining goal: h22Formula.Unsat.
