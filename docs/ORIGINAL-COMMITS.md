# Original Commits Mapping

Old-repository commit SHAs (from `georgeee/mini-consensus-lean`) cited anywhere in this repository or in historical review/rollout records can be looked up in the table below or via `git log --grep <sha>` using the `Original-commit:` trailer.

| Original Short SHA | Original Full SHA | New Full SHA | Subject |
| :--- | :--- | :--- | :--- |
| `3a22bf1` | `3a22bf11bc3fce950a2dab24aa86c886df0854dc` | `1c87fe86bedb417d3dda3e80a5475a9708e58b8d` | memory: three-way audit round record (the truths not to regress) |
| `e21376d` | `e21376d39025a8e0f134430bad0ad7661050133c` | `10419ab25cc77471fdbe5e6fd74daa5bd707dbb7` | paper2 p1: abstract + intro (AN/1, AN/2, AN/3, AN/4) |
| `7d8890c` | `7d8890c908f48ebda02b118ec2b6526f2279cf26` | `6e0612608b9ec9864560790ad2b5fbac54253faa` | paper2 p2: intro engineering claim + modes 1-2 (AN/5, AN/6, AN/7, AN/8) |
| `3ee3deb` | `3ee3debe337025ea8e48b25388629527c208c8c3` | `7bc1ffa30db8e967b44f477fae6e3fb43f26aab8` | paper2 p4: chain validity + what a node holds (AN/10, AN/11) |
| `07e95f4` | `07e95f4f58d6611db6f309e27287fac1f8c27ef5` | `16312174181826cd6ec1096311600993f1d1735c` | paper2 p6: Assumptions 2 and 3 (AN/12, AN/13) |
| `3077827` | `3077827f20a7f698808b84c8e64e44e24823109e` | `c92510d5c44cb4df5a9eac8a3b3f5eea6b919883` | paper2 p7: results order, Thm 1 caveat, timed model (AN/14, AN/15, AN/16) |
| `fcd6452` | `fcd6452ae4c87254d5ec6271ce19b7c6a64f7610` | `4785a423a237f65ff5be6fadcef4164119293680` | paper2 p9: state the 5n budget before deriving it (AN/18, AN/19) |
| `e527ee5` | `e527ee5a77114bccdafbeaa37ff44b8eca7cfd47` | `983c77895a340afe51c720d2ccc215acd1e5fb5f` | paper2 p10: gloss the floor, say what theft times buy (AN/22, AN/24) |
| `4d950bb` | `4d950bbfbad6e913e40b7cd1fb5ad35c339f234b` | `2a7ef4c5b15868ab3e81044626fcf13247aba645` | paper2 p11: drop the redundant length clause (AN/25) |
| `60bd4bd` | `60bd4bd2e41f0f62613fabc6e3a25cc96fea4255` | `c6aa281d6fb33615f38317951053d9d62561f652` | paper2 p13: trim the prover-cost aside (AN/32) |
| `8b8b766` | `8b8b766b51b52be1c066625652d011dcc486e004` | `c4cdd05c335b5060bfd44a3dcfe4331f1592fbef` | paper2 p16: appendix -- recency window, no-back-dating scope (AN/33, AN/34) |
| `557f52b` | `557f52b9a2bf2d781f784820b2cf6be85f8c9008` | `aec707fac9ab8f1048cea7b98e7248e01eb790a0` | rollout: preserve the planning record (maps, three designs, salvage) |
| `64fbf03` | `64fbf0398427022780c5e3fcc5b01e038ddb6d42` | `134f5bec8ca9440ca53f7e4213bc80dace3f4637` | rollout: salvage the last two interrupted runs; answers + provisional ordering |
| `b6b9f09` | `b6b9f097369cf835b9ec16dd463eae7c1f445f19` | `8c210259b829e06b69c6fef1ce123569cfc5aeb4` | rollout: close the completeness audit |
| `3314664` | `33146646bffe7a4820cbd72eed4259d1eb8276fb` | `10eea416584d190208b46d817a4e9e5f5a35cdea` | rollout notes: log the plan-completion phase kickoff |
| `0de355b` | `0de355b459070a5841ef5d2a8157db30b543297f` | `41587cc02da81194fc786b38926cf09d9b4fb924` | rollout: finalize ROLLOUT_PLAN.md from the completed design+review pass |
| `b832419` | `b83241971af8004aa6774316f8017d72ae748f5f` | `10f6faeb3b9d9ede716870edb6a1832fba0263cd` | rollout: add the recovered sequencer output as supplementary record |
| `9332430` | `93324309726a2f12bd33c941c3747aa80a3d91a5` | `0089eedf8151d5e03633b8236a43f83327eda089` | rollout: land the design+verdict artifacts backing ROLLOUT_PLAN.md |
| `9eaadcd` | `9eaadcd0b8a7b4f4cd95d14f1a5254db1368d3a8` | `67bddf6e73d91dce84d82663f894a2def9c903e9` | W6: no-back-dating obstruction witnesses, landed and axiom-clean |
| `7017446` | `7017446f3e07a0d9a3a016a88a8fbee40cc3ea44` | `b5ec839c49de81f04850573b324df428e1dca231` | W4: induction over syncs, landed and axiom-clean |
| `71a5fa3` | `71a5fa3fe6bb9e0c3e49065974d84b008feb27d3` | `fde2b76a3d9a4af68fb4ab7809c4ae24440da0d6` | W3a: timed theft layer for mode 1, landed and axiom-clean |
| `fc3d08b` | `fc3d08bf5cde480d0fa7c9592b6687952d85f6b6` | `25c74b5dc11fcf6a9f03c7b50f381fa99d6c0d82` | W2: mode 1 anchored/trailing-5n client rule at the certificate level |
| `d59d244` | `d59d244153ba3b74a62af1288adfab7ddf107401` | `a4a7d4b4db11d7e8d4704c3cce8dbf6104004190` | W1: mode 3 (free-cadence lockstep) at the certificate level |
| `8df8b0c` | `8df8b0cb77ab39cc71701330c6636f8069d3e7c9` | `e4011703e890d7e45f08e669149d3685c5054f84` | W5: mode 3 per-generation census (D1-prime-full), confirmation depth 2n |
| `726d320` | `726d320d0be27407fc0090075d60852796b7cda7` | `2d30e4238ede96430502b4bfcfda9123f1952e3a` | W3b: time-aware signature surface, tightened census, larger F_max (stretch) |
| `5413d0d` | `5413d0da6e3229855ac88ec1d82dfeab3ffe5855` | `c13719d4ed20163bacfd0e18c53ac5185ecb8563` | Close out the rollout plan: all seven scoped work items landed |
| `14d2d11` | `14d2d1167f437d5f88c19b0e9172dad3238b14c2` | `3baf02c3ae1dc7fcab2548902aac3ab2f1edeead` | Review pass: fix a vacuous separation theorem, prove what replaces it |
| `29527a9` | `29527a917a77f02e1635ddb769c73565cf3e685e` | `985c613cc175b84c5d13ea30a158b9d525e7bf08` | Second review round: paper edits vs Lean, sharp-depth lemma, wording proposal |
| `a8b0ab3` | `a8b0ab3810f8ca652b67847f58c43c0bafc933da` | `0854560f9e08245d63e318cbad74ffd31c8e9198` | Annotation review report (HTML), adversarially reviewed |
| `9271ba5` | `9271ba56e5496eb430f1ed325ce03a18ae69e135` | *(dropped — became empty after filtering)* | Add HANDOFF.md for session continuity |
| `31535ec` | `31535ec74f08a934588e6d466932eda67fda4253` | `ff3f1b4d3d247edad04475923ac74f8e4c500266` | Add the Yak header to the paper |

