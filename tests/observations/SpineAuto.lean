-- SPDX-License-Identifier: AGPL-3.0-only
import tests.observations.SpineClients
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
set_option Elab.async false
optimize_observations tally as tallyFast
optimize_observations first as firstFast
optimize_observations nested as nestedFast
optimize_observations codes as codesFast

example : tally = tallyFast := tallyFast_link
example : nested = nestedFast := nestedFast_link
example : first = firstFast := firstFast_link
example : codes = codesFast := codesFast_link
#print axioms tallyFast_link
#print axioms firstFast_link
#print axioms nestedFast_link
#print axioms codesFast_link
