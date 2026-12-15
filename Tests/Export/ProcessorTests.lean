import VampireHammer.Export.Processors

open Lean VampireHammer.Export.Internal.Processors

#guard affinityCount? "Name:\tlean\nCpus_allowed_list:\t12\nMems_allowed_list:\t0\n" == some 1
#guard affinityCount? "Cpus_allowed_list:\t0-3,7,10-12\n" == some 8
#guard affinityCount? "Cpus_allowed_list:\t0-127" == some 128
#guard affinityCount? "Cpus_allowed:\tff\n" == none
#guard affinityCount? "Cpus_allowed_list:\t" == none
#guard affinityCount? "Cpus_allowed_list:\t4-2" == none
#guard affinityCount? "Cpus_allowed_list:\t0-3,3" == none
#guard affinityCount? "Cpus_allowed_list:\t1,unknown" == none

-- A zero cap fills the allocation. Setting the portfolio cap and turning
-- off parallel search are independent controls.
#guard portfolioWorkers (withBudget {} 1) == 1
#guard portfolioWorkers (withBudget (({} : Options).setBool `vampire.parallel false) 4) == 4
#guard portfolioWorkers (withBudget (({} : Options).set `vampire.portfolioCores 1) 4) == 1
#guard portfolioWorkers (withBudget (({} : Options).set `vampire.portfolioCores 6) 2) == 2
