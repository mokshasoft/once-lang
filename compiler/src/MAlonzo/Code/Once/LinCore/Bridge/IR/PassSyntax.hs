{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Bridge.IR.PassSyntax._._∋[_]_
d__'8715''91'_'93'__14 a0 a1 a2 a3 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Blk
d_Blk_34 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Body
d_Body_36 a0 a1 a2 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Cx
d_Cx_44 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Gd
d_Gd_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_54 = erased
-- Once.LinCore.Bridge.IR.PassSyntax._.Gr
d_Gr_56 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Hold
d_Hold_58 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Kd
d_Kd_64 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.LF
d_LF_72 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.LF∙
d_LF'8729'_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_74 ~v0 = du_LF'8729'_74
du_LF'8729'_74 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_74
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Bridge.IR.PassSyntax._.LTm
d_LTm_76 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_76 = erased
-- Once.LinCore.Bridge.IR.PassSyntax._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg
d_Sg_100 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.IR.PassSyntax._.scod
d_scod_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_402 ~v0 = du_scod_402
du_scod_402 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_402 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700
-- Once.LinCore.Bridge.IR.PassSyntax._.sdom
d_sdom_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_404 ~v0 = du_sdom_404
du_sdom_404 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_404 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.Bridge.IR.PassSyntax._.⌜_⌝
d_'8988'_'8989'_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_440 ~v0 = du_'8988'_'8989'_440
du_'8988'_'8989'_440 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_440
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.cod
d_cod_662 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_662 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.dom
d_dom_664 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_664 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.env
d_env_666 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_666 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.gr
d_gr_668 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_668 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.kd
d_kd_670 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_670 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig.info
d_info_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig.sA
d_sA_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig.sB
d_sB_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.IR
d_IR_770 a0 a1 a2 a3 = ()
data T_IR_770
  = C_id_786 |
    C__'8728'__794 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                   T_IR_770 T_IR_770 |
    C_'10216'_'44'_'10217'_802 T_IR_770 T_IR_770 | C_fst_808 |
    C_snd_814 | C_inl_820 | C_inr_826 | C_case_834 T_IR_770 T_IR_770 |
    C_terminal_838 | C_initial_842 | C_curry_854 T_IR_770 AgdaAny |
    C_apply_862 | C_In_866 | C_out'45'μ_870 | C_Cata_878 T_IR_770 |
    C_Ana_888 T_IR_770 T_BlkIR_776 | C_Out_892 | C_in'45'ν_896 |
    C_Iter_906 T_IR_770 T_BlkIR_776 | C_const_910 AgdaAny |
    C_SigOp_914 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 |
    C_Call_924 Integer MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
               MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740
-- Once.LinCore.Bridge.IR.PassSyntax._.BlkIR
d_BlkIR_776 a0 a1 a2 a3 a4 = ()
data T_BlkIR_776
  = C_i'45'id_928 | C_i'45''8728'_940 T_BlkIR_776 T_BlkIR_776 |
    C_i'45'pair_952 T_BlkIR_776 T_BlkIR_776 | C_i'45'fst_958 |
    C_i'45'snd_964 | C_i'45'inl_970 | C_i'45'inr_976 |
    C_i'45'case_988 T_BlkIR_776 T_BlkIR_776 | C_i'45'term_992 |
    C_i'45'init_996 | C_i'45'curry_1010 | C_i'45'apply_1016 |
    C_i'45'In_1020 | C_i'45'out_1024 | C_i'45'cata_1034 T_BlkIR_776 |
    C_i'45'ana_1046 | C_i'45'Out_1050 | C_i'45'inν_1054 |
    C_i'45'const_1060 | C_i'45'op_1064 | C_i'45'call_1074
-- Once.LinCore.Bridge.IR.PassSyntax._.GdIR
d_GdIR_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> T_IR_770 -> ()
d_GdIR_782 = erased
-- Once.LinCore.Bridge.IR.PassSyntax.dropl
d_dropl_1088 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_dropl_1088 ~v0 ~v1 ~v2 v3 = du_dropl_1088 v3
du_dropl_1088 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_dropl_1088 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
-- Once.LinCore.Bridge.IR.PassSyntax.k-dropl
d_k'45'dropl_1098 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'dropl_1098 ~v0 ~v1 ~v2 ~v3 = du_k'45'dropl_1098
du_k'45'dropl_1098 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'dropl_1098
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
-- Once.LinCore.Bridge.IR.PassSyntax.withE
d_withE_1108 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_withE_1108 ~v0 v1 v2 ~v3 v4 = du_withE_1108 v1 v2 v4
du_withE_1108 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_withE_1108 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
-- Once.LinCore.Bridge.IR.PassSyntax.k-withE
d_k'45'withE_1122 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'withE_1122 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'withE_1122 v5
du_k'45'withE_1122 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'withE_1122 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446 v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
-- Once.LinCore.Bridge.IR.PassSyntax.copyIn
d_copyIn_1134 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_copyIn_1134 ~v0 v1 v2 ~v3 v4 = du_copyIn_1134 v1 v2 v4
du_copyIn_1134 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_copyIn_1134 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
-- Once.LinCore.Bridge.IR.PassSyntax.k-copyIn
d_k'45'copyIn_1148 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'copyIn_1148 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'copyIn_1148 v5
du_k'45'copyIn_1148 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'copyIn_1148 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446 v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
-- Once.LinCore.Bridge.IR.PassSyntax.mapL
d_mapL_1162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mapL_1162 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_mapL_1162 v4 v5 v6
du_mapL_1162 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mapL_1162 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v3
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v3
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v3)
                   (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                (coe du_mapL_1162 (coe v0) (coe v3) (coe v2)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v4)
                   (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                (coe du_mapL_1162 (coe v0) (coe v4) (coe v2)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
             (coe du_mapL_1162 (coe v0) (coe v3) (coe v2))
             (coe du_mapL_1162 (coe v0) (coe v4) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.k-mapL
d_k'45'mapL_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'mapL_1202 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7
  = du_k'45'mapL_1202 v5 v7
du_k'45'mapL_1202 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'mapL_1202 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inl_1322)
                (coe du_k'45'mapL_1202 (coe v2) (coe v1)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330)
                (coe du_k'45'mapL_1202 (coe v3) (coe v1)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
             (coe du_k'45'mapL_1202 (coe v2) (coe v1))
             (coe du_k'45'mapL_1202 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.InS
d_InS_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_InS_1230 ~v0 v1 = du_InS_1230 v1
du_InS_1230 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_InS_1230 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 (coe v0))
-- Once.LinCore.Bridge.IR.PassSyntax.inco
d_inco_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_inco_1238 ~v0 ~v1 v2 = du_inco_1238 v2
du_inco_1238 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_inco_1238 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
      (coe
         du_mapL_1162 (coe du_InS_1230 (coe v0)) (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 (coe v0)))
         (coe
            du_mapL_1162 (coe du_InS_1230 (coe v0)) (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190))
-- Once.LinCore.Bridge.IR.PassSyntax.k-inco
d_k'45'inco_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'inco_1246 ~v0 ~v1 v2 = du_k'45'inco_1246 v2
du_k'45'inco_1246 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'inco_1246 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344
      (coe
         du_k'45'mapL_1202 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
         (coe
            du_k'45'mapL_1202 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'nout_1594))
-- Once.LinCore.Bridge.IR.PassSyntax.tr
d_tr_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_tr_1256 ~v0 ~v1 v2 v3 v4 = du_tr_1256 v2 v3 v4
du_tr_1256 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_tr_1256 v0 v1 v2
  = case coe v2 of
      C_id_786 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C__'8728'__794 v4 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe du_tr_1256 (coe v4) (coe v1) (coe v6))
             (coe du_tr_1256 (coe v0) (coe v4) (coe v7))
      C_'10216'_'44'_'10217'_802 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                       (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                       (coe du_tr_1256 (coe v0) (coe v8) (coe v6))
                       (coe du_tr_1256 (coe v0) (coe v9) (coe v7)))
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fst_808
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932))
      C_snd_814
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
      C_inl_820 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
      C_inr_826 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
      C_case_834 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (coe du_tr_1256 (coe v8) (coe v1) (coe v6))
                    (coe du_tr_1256 (coe v9) (coe v1) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_terminal_838
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
      C_initial_842
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
      C_curry_854 v7 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v9 v10 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                          (coe v11))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                          (coe
                             du_tr_1256
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                (coe v11))
                             (coe v12) (coe v7)))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v11))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))
                    (coe
                       du_tr'45'gd_1280 (coe v10) (coe v0) (coe v11) (coe v12) (coe v7)
                       (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_apply_862
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v8 v9 v10 v11
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v9)
                                 (coe v10) (coe v1))
                              (coe v1))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_In_866 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
      C_out'45'μ_870
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
      C_Cata_878 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                              (coe v1))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v9
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v7))
                                 MAlonzo.Code.Once.SourcePath.d_unplaced_72
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                       (coe v7)
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                             (coe v9)
                                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782))
                                          (coe v1)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                                       (coe
                                          du_tr_1256
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                             (coe v7)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                (coe v9) (coe v1)))
                                          (coe v1) (coe v6)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                (coe v9)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782))
                                             (coe v1)))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094))
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Ana_888 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v10
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160) (coe v9)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v10)
                                    (coe v9)))
                              (coe v9))
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                                       (coe
                                          du_tr_1256 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                             (coe v10) (coe v9))
                                          (coe v6)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                          (coe v9))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446
                                       (coe
                                          du_tr'45'blk_1266 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                             (coe v10) (coe v9))
                                          (coe v6) (coe v7)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Out_892 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
      C_in'45'ν_896
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v4
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160)
                          (coe du_InS_1230 (coe v4))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v4)
                             (coe du_InS_1230 (coe v4))))
                       (coe du_InS_1230 (coe v4)))
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v4)
                             (coe v1)))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134
                             (coe du_inco_1238 (coe v4)) (coe du_k'45'inco_1246 (coe v4)))
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Iter_906 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v8)
                       (coe v1))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                                (coe
                                   du_tr_1256 (coe v0)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v1)
                                      (coe v9))
                                   (coe v6)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v9))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094))
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446
                                (coe
                                   du_tr'45'blk_1266 (coe v0)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v1)
                                      (coe v9))
                                   (coe v6) (coe v7)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498))
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_const_910 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v4
      C_SigOp_914 v3
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v3
      C_Call_924 v3 v4 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 (coe v3)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                (coe v0))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v4 v7)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                   (coe v0))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138) v3
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154) v4
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) v0 v1 v7)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.tr-blk
d_tr'45'blk_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 ->
  T_BlkIR_776 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_tr'45'blk_1266 ~v0 ~v1 v2 v3 v4 v5
  = du_tr'45'blk_1266 v2 v3 v4 v5
du_tr'45'blk_1266 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 ->
  T_BlkIR_776 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_tr'45'blk_1266 v0 v1 v2 v3
  = case coe v3 of
      C_i'45'id_928
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      C_i'45''8728'_940 v9 v10
        -> case coe v2 of
             C__'8728'__794 v12 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                    (coe du_tr'45'blk_1266 (coe v12) (coe v1) (coe v14) (coe v9))
                    (coe du_tr'45'blk_1266 (coe v0) (coe v12) (coe v15) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'pair_952 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v2 of
                    C_'10216'_'44'_'10217'_802 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                              (coe du_tr'45'blk_1266 (coe v0) (coe v11) (coe v16) (coe v9))
                              (coe du_tr'45'blk_1266 (coe v0) (coe v12) (coe v17) (coe v10)))
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dup_1308)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'fst_958
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ_1256)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314))
      C_i'45'snd_964
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
      C_i'45'inl_970
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inl_1322
      C_i'45'inr_976
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330
      C_i'45'case_988 v9 v10
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
               -> case coe v2 of
                    C_case_834 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344
                           (coe du_tr'45'blk_1266 (coe v11) (coe v1) (coe v16) (coe v9))
                           (coe du_tr'45'blk_1266 (coe v12) (coe v1) (coe v17) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'term_992
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314
      C_i'45'init_996
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'zero_1350
      C_i'45'curry_1010
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542
      C_i'45'apply_1016
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lend_1436
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bev_1556)))
      C_i'45'In_1020
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'in_1366
      C_i'45'out_1024
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'out_1372
      C_i'45'cata_1034 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
                      -> case coe v2 of
                           C_Cata_878 v15
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220)))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lend_1436
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'cata_1390
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446
                                              (coe
                                                 du_tr'45'blk_1266
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                    (coe v9)
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                          (coe v11)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782))
                                                       (coe v1)))
                                                 (coe v1) (coe v15) (coe v8)))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274)))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'ana_1046
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'unf_1588)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
      C_i'45'Out_1050
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'nout_1594
      C_i'45'inν_1054
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'unf_1588)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inl_1322))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
      C_i'45'const_1060
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'const_1602
      C_i'45'op_1064
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'op_1608
      C_i'45'call_1074
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'app_1424)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'clo_1410)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.tr-gd
d_tr'45'gd_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 -> AgdaAny -> AgdaAny
d_tr'45'gd_1280 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_tr'45'gd_1280 v1 v3 v4 v5 v6 v7
du_tr'45'gd_1280 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 -> AgdaAny -> AgdaAny
du_tr'45'gd_1280 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446
                (coe
                   du_tr'45'blk_1266
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                      (coe v2))
                   (coe v3) (coe v4) (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.Prog
d_Prog_1344 a0 a1 = ()
data T_Prog_1344
  = C_ε_1346 | C__'9657'_'8739'__1358 T_Prog_1344 T_IR_770 AgdaAny
-- Once.LinCore.Bridge.IR.PassSyntax.tr-def
d_tr'45'def_1370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 -> AgdaAny -> AgdaAny
d_tr'45'def_1370 ~v0 v1 ~v2 v3 v4 v5 v6
  = du_tr'45'def_1370 v1 v3 v4 v5 v6
du_tr'45'def_1370 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_770 -> AgdaAny -> AgdaAny
du_tr'45'def_1370 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe du_tr'45'blk_1266 (coe v1) (coe v2) (coe v3) (coe v4))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.trP
d_trP_1376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  T_Prog_1344 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522
d_trP_1376 ~v0 v1 v2 = du_trP_1376 v1 v2
du_trP_1376 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  T_Prog_1344 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522
du_trP_1376 v0 v1
  = case coe v1 of
      C_ε_1346 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2524
      C__'9657'_'8739'__1358 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v9 v10
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v11 v12 v13 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2530
                           (coe du_trP_1376 (coe v9) (coe v6))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2508
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14
                                 (coe du_tr_1256 (coe v14) (coe v15) (coe v7))
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886))
                              (coe
                                 du_tr'45'def_1370 (coe v12) (coe v14) (coe v15) (coe v7) (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
