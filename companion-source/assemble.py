"""Build the full companion from the preceding twelve-page PDF and the revised measurement section."""
import pymupdf as pdf
import subprocess
import sys
from pathlib import Path
from hashlib import sha256
base, extension, output = map(Path, sys.argv[1:])
assert len({p.resolve() for p in (base,extension,output)}) == 3
assert sha256(base.read_bytes()).hexdigest() == '0d4d5f5c45610d68b80c6d8b21ffb549f0da7ce8d8efa2b974303aaea6080024'
def font(name):
    return subprocess.check_output(['kpsewhich',name],text=True).strip()
regular=font('LinBiolinum_R.otf')
bold=font('LinBiolinum_RB.otf')
doc=pdf.open(base)
sec=pdf.open(extension)
assert len(doc)==12 and len(sec)==2
toc=doc.get_toc(simple=False)
doc.insert_pdf(sec)
doc.set_toc(toc+[[1,'8 Measurements for the article',13],[2,'8.1 Leipzig and baseline comparisons',13],
                 [2,'8.2 Multi-atom queries and scaling',13],[2,'8.3 Cost of local supports',14],
                 [2,'8.4 Audit certificates',14],[2,'8.5 Search and dense margins',14]])
color=(20/255,103/255,94/255)
for n in [0,4,5,6,7,8,9,11]:
    page=doc[n]
    if n==0:
        text='For the measurements in Section 9 of the article, see Section 8 of this companion (pp. 13–14).'
        width=pdf.Font(fontfile=bold).text_length(text,fontsize=9.1)
        assert width<504
        page.insert_text(((612-width)/2,130),text,fontsize=9.1,fontname="GuideBold",fontfile=bold,color=color)
        box=pdf.Rect(54,120,558,134)
    else:
        guide='Historical measurements' if n!=11 else 'Experimental replay'
        page.insert_text((54,64),guide,fontsize=9,fontname="GuideBold",fontfile=bold,color=color)
        text='Article timings and verification protocol     /     Section 8, pp. 13–14'
        width=pdf.Font(fontfile=regular).text_length(text,fontsize=9)
        page.insert_text((558-width,64),text,fontsize=9,fontname="Guide",fontfile=regular,color=color)
        page.draw_line((54,70),(558,70),color=(0.7,0.8,0.81),width=.45)
        box=pdf.Rect(54,52,558,70)
    page.insert_link({'kind':pdf.LINK_GOTO,'from':box,'page':12,'to':pdf.Point(0,0)})
doc.subset_fonts()
doc.save(output,garbage=3,deflate=True)
