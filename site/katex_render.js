const katex=require('katex');const fs=require('fs');
const items=JSON.parse(fs.readFileSync(0,'utf8'));
const out=items.map(([tex,display])=>{try{return katex.renderToString(tex,{displayMode:display,throwOnError:true,strict:'ignore'})}catch(e){return 'ERROR:'+e.message}});
process.stdout.write(JSON.stringify(out));
