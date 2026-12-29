// Untrusted witness generator reusing the original trace writer.
#define main original_main
#include "../certificate/verify.cpp"
#undef main
#include <sstream>

template<size_t n>
int locate(const I (&axis)[n], I lo, I hi) {
    int i = int(upper_bound(axis,axis+n,lo)-axis)-1;
    assert(0 <= i && i+1 < int(n) && lo < hi && hi <= axis[i+1]);
    return i;
}

// Two-byte word count, then packed unsigned 48-bit words, little endian.
// No clipping flags, no control indices, no objective values, no pass bits.
string frame(const Box &u) {
    auto [l,h] = u;
    Cell c{locate(A,l.a,h.a),locate(B,l.b,h.b),locate(C,l.z,h.z)};
    ostringstream trace;
    eval(u,c,&trace);
    istringstream src(trace.str());
    string data(2,'\0');
    auto word = [&] {
        I x = -1;
        src >> x;
        assert(src && x >= 0 && x < (I(1)<<48));
        for(int i=0;i<6;i++) data.push_back(char((x>>(8*i)) & 255));
    };
    for(int i=0;i<6+44;i++) word();
    int clip,a,b;
    while(src >> clip >> a >> b)
        for(int i=0;i<33*6;i++) word();
    assert(src.eof());
    size_t n = (data.size()-2)/6;
    assert(n <= 65535);
    data[0]=char(n & 255); data[1]=char(n>>8);
    return data;
}
int main(int argc,char **argv) {
    if(argc != 4) {
        cerr << "Usage: export mesh.txt leaves.txt witnesses.bin\n"; return 2;
    }
    ifstream in(argv[1]);
    for(auto &x:A)in>>x;
    for(auto &x:B)in>>x;
    for(auto &x:C)in>>x;
    for(auto &a:M)for(auto &b:a)for(auto &g:b)for(auto &d:g)in>>d;
    assert(in);
    check_data();

    ifstream list(argv[2]);
    ofstream out(argv[3],ios::binary);
    assert(list && out);
    unsigned count=0;
    while(true) {
        vector<Box> boxes;
        Box u;
        while(boxes.size()<2048 && list>>u.l.a>>u.h.a>>u.l.b>>u.h.b>>u.l.z>>u.h.z)
            boxes.push_back(u);
        if(boxes.empty()) break;
        vector<string> frames(boxes.size());
        #pragma omp parallel for schedule(dynamic, 8)
        for(int i=0;i<int(boxes.size());i++) frames[i]=frame(boxes[i]);
        for(auto &s:frames) out.write(s.data(),s.size());
        assert(out);
        count += unsigned(boxes.size());
    }
    out.close();
    assert(list.eof() && out && count);
    cout << "Witness frames " << count << '\n';
}
