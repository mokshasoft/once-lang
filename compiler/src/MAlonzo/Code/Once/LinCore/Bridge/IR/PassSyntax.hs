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
d_scod_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_408 ~v0 = du_scod_408
du_scod_408 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_408 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700
-- Once.LinCore.Bridge.IR.PassSyntax._.sdom
d_sdom_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_410 ~v0 = du_sdom_410
du_sdom_410 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_410 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.Bridge.IR.PassSyntax._.⌜_⌝
d_'8988'_'8989'_446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_446 ~v0 = du_'8988'_'8989'_446
du_'8988'_'8989'_446 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_446
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.cod
d_cod_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.dom
d_dom_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.env
d_env_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.gr
d_gr_680 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_680 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sg.kd
d_kd_682 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_682 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig.info
d_info_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig.sA
d_sA_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.Sig.sB
d_sB_690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_690 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Bridge.IR.PassSyntax._.IR
d_IR_782 a0 a1 a2 a3 = ()
data T_IR_782
  = C_id_798 |
    C__'8728'__806 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                   T_IR_782 T_IR_782 |
    C_'10216'_'44'_'10217'_814 T_IR_782 T_IR_782 | C_fst_820 |
    C_snd_826 | C_inl_832 | C_inr_838 | C_case_846 T_IR_782 T_IR_782 |
    C_terminal_850 | C_initial_854 | C_curry_866 T_IR_782 AgdaAny |
    C_apply_874 | C_In_878 | C_out'45'μ_882 | C_Cata_890 T_IR_782 |
    C_Ana_900 T_IR_782 T_BlkIR_788 | C_Out_904 | C_in'45'ν_908 |
    C_Iter_918 T_IR_782 T_BlkIR_788 | C_const_922 AgdaAny |
    C_SigOp_926 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 |
    C_Call_936 Integer MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
               MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740
-- Once.LinCore.Bridge.IR.PassSyntax._.BlkIR
d_BlkIR_788 a0 a1 a2 a3 a4 = ()
data T_BlkIR_788
  = C_i'45'id_940 | C_i'45''8728'_952 T_BlkIR_788 T_BlkIR_788 |
    C_i'45'pair_964 T_BlkIR_788 T_BlkIR_788 | C_i'45'fst_970 |
    C_i'45'snd_976 | C_i'45'inl_982 | C_i'45'inr_988 |
    C_i'45'case_1000 T_BlkIR_788 T_BlkIR_788 | C_i'45'term_1004 |
    C_i'45'init_1008 | C_i'45'curry_1022 | C_i'45'apply_1028 |
    C_i'45'In_1032 | C_i'45'out_1036 | C_i'45'cata_1046 T_BlkIR_788 |
    C_i'45'ana_1058 | C_i'45'Out_1062 | C_i'45'inν_1066 |
    C_i'45'const_1072 | C_i'45'op_1076 | C_i'45'call_1086
-- Once.LinCore.Bridge.IR.PassSyntax._.GdIR
d_GdIR_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> T_IR_782 -> ()
d_GdIR_794 = erased
-- Once.LinCore.Bridge.IR.PassSyntax.dropl
d_dropl_1100 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_dropl_1100 ~v0 ~v1 ~v2 v3 = du_dropl_1100 v3
du_dropl_1100 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_dropl_1100 v0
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
d_k'45'dropl_1110 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'dropl_1110 ~v0 ~v1 ~v2 ~v3 = du_k'45'dropl_1110
du_k'45'dropl_1110 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'dropl_1110
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
-- Once.LinCore.Bridge.IR.PassSyntax.withE
d_withE_1120 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_withE_1120 ~v0 v1 v2 ~v3 v4 = du_withE_1120 v1 v2 v4
du_withE_1120 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_withE_1120 v0 v1 v2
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
d_k'45'withE_1134 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'withE_1134 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'withE_1134 v5
du_k'45'withE_1134 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'withE_1134 v0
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
d_copyIn_1146 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_copyIn_1146 ~v0 v1 v2 ~v3 v4 = du_copyIn_1146 v1 v2 v4
du_copyIn_1146 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_copyIn_1146 v0 v1 v2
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
d_k'45'copyIn_1160 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'copyIn_1160 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'copyIn_1160 v5
du_k'45'copyIn_1160 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'copyIn_1160 v0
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
d_mapL_1174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mapL_1174 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_mapL_1174 v4 v5 v6
du_mapL_1174 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mapL_1174 v0 v1 v2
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
                (coe du_mapL_1174 (coe v0) (coe v3) (coe v2)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v4)
                   (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                (coe du_mapL_1174 (coe v0) (coe v4) (coe v2)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
             (coe du_mapL_1174 (coe v0) (coe v3) (coe v2))
             (coe du_mapL_1174 (coe v0) (coe v4) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.k-mapL
d_k'45'mapL_1214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'mapL_1214 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7
  = du_k'45'mapL_1214 v5 v7
du_k'45'mapL_1214 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'mapL_1214 v0 v1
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
                (coe du_k'45'mapL_1214 (coe v2) (coe v1)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330)
                (coe du_k'45'mapL_1214 (coe v3) (coe v1)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
             (coe du_k'45'mapL_1214 (coe v2) (coe v1))
             (coe du_k'45'mapL_1214 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.InS
d_InS_1242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_InS_1242 ~v0 v1 = du_InS_1242 v1
du_InS_1242 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_InS_1242 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 (coe v0))
-- Once.LinCore.Bridge.IR.PassSyntax.inco
d_inco_1250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_inco_1250 ~v0 ~v1 v2 = du_inco_1250 v2
du_inco_1250 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_inco_1250 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
      (coe
         du_mapL_1174 (coe du_InS_1242 (coe v0)) (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 (coe v0)))
         (coe
            du_mapL_1174 (coe du_InS_1242 (coe v0)) (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190))
-- Once.LinCore.Bridge.IR.PassSyntax.k-inco
d_k'45'inco_1258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'inco_1258 ~v0 ~v1 v2 = du_k'45'inco_1258 v2
du_k'45'inco_1258 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'inco_1258 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344
      (coe
         du_k'45'mapL_1214 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
         (coe
            du_k'45'mapL_1214 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'nout_1594))
-- Once.LinCore.Bridge.IR.PassSyntax.tr
d_tr_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_tr_1268 ~v0 ~v1 v2 v3 v4 = du_tr_1268 v2 v3 v4
du_tr_1268 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_tr_1268 v0 v1 v2
  = case coe v2 of
      C_id_798 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C__'8728'__806 v4 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe du_tr_1268 (coe v4) (coe v1) (coe v6))
             (coe du_tr_1268 (coe v0) (coe v4) (coe v7))
      C_'10216'_'44'_'10217'_814 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                       (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                       (coe du_tr_1268 (coe v0) (coe v8) (coe v6))
                       (coe du_tr_1268 (coe v0) (coe v9) (coe v7)))
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fst_820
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
      C_snd_826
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
      C_inl_832 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
      C_inr_838 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
      C_case_846 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (coe du_tr_1268 (coe v8) (coe v1) (coe v6))
                    (coe du_tr_1268 (coe v9) (coe v1) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_terminal_850
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
      C_initial_854
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
      C_curry_866 v7 v8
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
                             du_tr_1268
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
                       du_tr'45'gd_1292 (coe v10) (coe v0) (coe v11) (coe v12) (coe v7)
                       (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_apply_874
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
      C_In_878 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
      C_out'45'μ_882
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
      C_Cata_890 v6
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
                                          du_tr_1268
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
      C_Ana_900 v6 v7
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
                                          du_tr_1268 (coe v0)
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
                                          du_tr'45'blk_1278 (coe v0)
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
      C_Out_904 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
      C_in'45'ν_908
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
                          (coe du_InS_1242 (coe v4))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v4)
                             (coe du_InS_1242 (coe v4))))
                       (coe du_InS_1242 (coe v4)))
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
                             (coe du_inco_1250 (coe v4)) (coe du_k'45'inco_1258 (coe v4)))
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Iter_918 v6 v7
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
                                   du_tr_1268 (coe v0)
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
                                   du_tr'45'blk_1278 (coe v0)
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
      C_const_922 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v4
      C_SigOp_926 v3
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v3
      C_Call_936 v3 v4 v7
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
d_tr'45'blk_1278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 ->
  T_BlkIR_788 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_tr'45'blk_1278 ~v0 ~v1 v2 v3 v4 v5
  = du_tr'45'blk_1278 v2 v3 v4 v5
du_tr'45'blk_1278 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 ->
  T_BlkIR_788 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_tr'45'blk_1278 v0 v1 v2 v3
  = case coe v3 of
      C_i'45'id_940
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      C_i'45''8728'_952 v9 v10
        -> case coe v2 of
             C__'8728'__806 v12 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                    (coe du_tr'45'blk_1278 (coe v12) (coe v1) (coe v14) (coe v9))
                    (coe du_tr'45'blk_1278 (coe v0) (coe v12) (coe v15) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'pair_964 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v2 of
                    C_'10216'_'44'_'10217'_814 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                              (coe du_tr'45'blk_1278 (coe v0) (coe v11) (coe v16) (coe v9))
                              (coe du_tr'45'blk_1278 (coe v0) (coe v12) (coe v17) (coe v10)))
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dup_1308)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'fst_970
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ_1256)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314))
      C_i'45'snd_976
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
      C_i'45'inl_982
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inl_1322
      C_i'45'inr_988
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330
      C_i'45'case_1000 v9 v10
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
               -> case coe v2 of
                    C_case_846 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344
                           (coe du_tr'45'blk_1278 (coe v11) (coe v1) (coe v16) (coe v9))
                           (coe du_tr'45'blk_1278 (coe v12) (coe v1) (coe v17) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'term_1004
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314
      C_i'45'init_1008
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'zero_1350
      C_i'45'curry_1022
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542
      C_i'45'apply_1028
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
      C_i'45'In_1032
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'in_1366
      C_i'45'out_1036
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'out_1372
      C_i'45'cata_1046 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
                      -> case coe v2 of
                           C_Cata_890 v15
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
                                                 du_tr'45'blk_1278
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
      C_i'45'ana_1058
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'unf_1588)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
      C_i'45'Out_1062
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'nout_1594
      C_i'45'inν_1066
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
      C_i'45'const_1072
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'const_1602
      C_i'45'op_1076
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'op_1608
      C_i'45'call_1086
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
d_tr'45'gd_1292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 -> AgdaAny -> AgdaAny
d_tr'45'gd_1292 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_tr'45'gd_1292 v1 v3 v4 v5 v6 v7
du_tr'45'gd_1292 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 -> AgdaAny -> AgdaAny
du_tr'45'gd_1292 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446
                (coe
                   du_tr'45'blk_1278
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
d_Prog_1356 a0 a1 = ()
data T_Prog_1356
  = C_ε_1358 | C__'9657'_'8739'__1370 T_Prog_1356 T_IR_782 AgdaAny
-- Once.LinCore.Bridge.IR.PassSyntax.tr-def
d_tr'45'def_1382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 -> AgdaAny -> AgdaAny
d_tr'45'def_1382 ~v0 v1 ~v2 v3 v4 v5 v6
  = du_tr'45'def_1382 v1 v3 v4 v5 v6
du_tr'45'def_1382 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_IR_782 -> AgdaAny -> AgdaAny
du_tr'45'def_1382 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe du_tr'45'blk_1278 (coe v1) (coe v2) (coe v3) (coe v4))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.PassSyntax.trP
d_trP_1388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  T_Prog_1356 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
d_trP_1388 ~v0 v1 v2 = du_trP_1388 v1 v2
du_trP_1388 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  T_Prog_1356 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
du_trP_1388 v0 v1
  = case coe v1 of
      C_ε_1358 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572
      C__'9657'_'8739'__1370 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v9 v10
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v11 v12 v13 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578
                           (coe du_trP_1388 (coe v9) (coe v6))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14
                                 (coe du_tr_1268 (coe v14) (coe v15) (coe v7))
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886))
                              (coe
                                 du_tr'45'def_1382 (coe v12) (coe v14) (coe v15) (coe v7) (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
