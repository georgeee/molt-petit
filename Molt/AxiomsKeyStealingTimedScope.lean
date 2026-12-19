import Molt.KeyStealingTimedScope

/-!
# Axiom audit — no-back-dating obstruction witnesses (Molt re-presentation)

Same discipline as `Molt/Axioms.lean`: a guarded `#print axioms` per
Molt-namespace theorem.
-/

-- Mode 2/3 witness, Molt re-presentation
/-- info: 'Molt.badSched_single_key_safe_not_enough' does not depend on any axioms -/
#guard_msgs in
#print axioms Molt.badSched_single_key_safe_not_enough
