# Use of AI

This is Section 17 of the paper (`paper/main.tex`), copied word for word. Only the LaTeX markup was turned into Markdown, and the cross-references were written out as numbers. If the two texts ever differ, the paper is the reference.

---

The authors chose the problems and directed the work. AI systems had a large part in finding the proofs, in writing the text, and in writing the Lean code.

*Line deletion.* Astra 6.3, used through OpenAI Codex, found and wrote the proof. Claude Opus 5.6 (Anthropic) checked each step and wrote the Lean proof. The proof of Proposition 7.1 was found during this formalization.

*Point deletion for q ≥ 4, the overlap lemma, the second moment, and Section 13.*
- James Sealtiel used Astra 6.3 of OpenAI, also through ChatGPT and Dot, and Muse. According to James Sealtiel, ChatGPT and Dot both use Astra.
- These systems took part in the mathematics, the text, the reviews and the Lean proofs.
- For the overlap lemma for line deletion and the calculation of the second moment, the material sent with them states that ChatGPT was used to develop and write them, and Muse for the independent Lean builds.
- According to James Sealtiel, Astra 6.3 developed the common overlap lemma and the shorter proof for point deletion and drafted their text, and Muse reviewed these arguments independently.
- James Sealtiel used Dot for the Lean code in the files `Unified*.lean`, `Partition.lean` and `Row*.lean`.
- For the end of the proof in Section 11.1, James Sealtiel states that Astra 6.3 found the row argument and helped draft the mathematical and literature revisions, that Dot prepared the Lean formalization and the accompanying edits of Sections 11.1 and 14, and that Muse independently reviewed the mathematical arguments.

*Point deletion for q = 3.* The disclosure of [11] describes the use of AI for that paper. It names Astra, Muse, Dot and ChatGPT, with the part of each.

*This paper.*
- Claude Opus 5.6 wrote the outline and this text from the sources, including the proofs in the common form with ε. It also wrote the program that checks the arithmetic of the draft.
- Another session of the same model checked the count behind the extension of the overlap lemma, and read the notes of James Sealtiel on the overlap lemma for line deletion and on the second moment. That session also searched the literature for Section 2.
- The session that wrote this text read the cited theorems of [2, 3, 4, 7] in the original papers.
- A further session of Claude Opus 5.6 checked the reply of James Sealtiel to the first draft, including the row argument of Section 11.1, rebuilt the Lean files of that reply, and printed the axioms of every name in Table 14.2. The same session also reviewed the later drafts and the files of the repository.
- Claude Opus 5.5, in other sessions, put the changes of the second and third drafts into the text, updated the program that checks the arithmetic, and prepared the README, the audit files and the other files of the repository that are not Lean proofs. It also corrected comments in nine Lean files, without changing their code.

**No person has checked the proofs line by line**, neither the written proofs nor the Lean code. Several of these checks were made by the same AI system, or by systems of the same kind, as the work that they check. So they are less independent than their number suggests. The authors are responsible for all errors.

---

The references in brackets are those of the paper:
- [2] Frankl and Füredi (1986);
- [3] Füredi (1981);
- [4] Füredi (1990);
- [7] Horsley and Singh (2018);
- [11] J. Sealtiel, *The exact covering number C(120, 40, 4) = 121*, <https://github.com/jamessmath/exact-covering-C120-40-4>, commit `cbbdffd`.
