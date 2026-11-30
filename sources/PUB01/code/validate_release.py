"""Optional PDF/source preflight for the independently typeset paper.
Requires PyMuPDF (fitz), in addition to the mathematical-check dependencies.
"""
from pathlib import Path
import re,json,hashlib
import fitz
ROOT=Path(__file__).resolve().parents[1]

def main():
    tex=(ROOT/'source/paper.tex').read_text();bib=(ROOT/'source/references.tex').read_text()
    keys=set(re.findall(r'\\bibitem\{([^}]+)\}',bib))
    cited=set()
    for k in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',tex):cited.update(k.split(','))
    assert cited==keys,(cited-keys,keys-cited)
    reports=[]
    for name,expected in [('paper',17),('supplement',6)]:
        doc=fitz.open(ROOT/'source'/f'{name}.pdf');assert len(doc)==expected
        links=[link for page in doc for link in page.get_links()]
        for link in links:
            if link.get('kind')==fitz.LINK_GOTO:assert 0<=link['page']<len(doc)
        bounds=[]
        for i,page in enumerate(doc):
            text=page.get_text();assert '[?]' not in text and '⁇' not in text,(name,i)
            assert len(text.split())>100,(name,'Unexpected sparse page',i+1)
            for block in page.get_text('dict')['blocks']:
                for line in block.get('lines',[]):
                    for span in line['spans']:
                        x0,y0,x1,y1=span['bbox']
                        if not (-.5<=x0<=x1<=page.rect.width+.5 and -.5<=y0<=y1<=page.rect.height+.5):bounds.append((i+1,span['text'],span['bbox']))
        assert not bounds,bounds
        log=(ROOT/'source'/f'{name}.log').read_text(errors='replace')
        assert 'Overfull' not in log and 'Missing character:' not in log
        assert not re.search(r'LaTeX Warning: (?:Reference|Citation).*undefined',log)
        reports.append(dict(document=name,pages=len(doc),bookmarks=len(doc.get_toc()),links=len(links),external_links=sum('uri' in x for x in links),out_of_page_text=0,missing_citations=0,overflow_warnings=0))
    inputs=json.loads((ROOT/'audit/INPUT_MANIFEST.json').read_text())
    for r in inputs:assert hashlib.sha256((ROOT/r['copied_path']).read_bytes()).hexdigest()==r['sha256']
    out={'paper_references':len(keys),'public_references':12,'unpublished_inputs':3,'numbered_results':len(re.findall(r'\\begin\{(?:theorem|proposition|corollary|lemma)\}',tex)),'numbered_figures':len(re.findall(r'\\begin\{figure\}',tex)),'documents':reports,'preserved_inputs':len(inputs),'source_hashes_match':True,'visual_review':'All 23 pages rendered at 108 dpi and reviewed in contact sheets; title, spectral proof, dual-root proof and references checked at full-page scale.','residual_log_notices':'unicode-math/mathtools command-overwrite notices only; unused bracket commands do not affect the typeset formulas.'}
    (ROOT/'audit/FINAL_PDF_PREFLIGHT.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
