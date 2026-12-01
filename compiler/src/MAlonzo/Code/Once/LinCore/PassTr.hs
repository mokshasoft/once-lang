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

module MAlonzo.Code.Once.LinCore.PassTr where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.PassTr._._∋[_]_
d__'8715''91'_'93'__10 a0 a1 a2 a3 = ()
-- Once.LinCore.PassTr._.Blk
d_Blk_30 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.PassTr._.Body
d_Body_32 a0 a1 a2 = ()
-- Once.LinCore.PassTr._.Cx
d_Cx_40 a0 = ()
-- Once.LinCore.PassTr._.Defs
d_Defs_42 a0 a1 = ()
-- Once.LinCore.PassTr._.Gd
d_Gd_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 -> ()
d_Gd_50 = erased
-- Once.LinCore.PassTr._.Gr
d_Gr_52 a0 = ()
-- Once.LinCore.PassTr._.Hold
d_Hold_54 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.PassTr._.Kd
d_Kd_60 a0 = ()
-- Once.LinCore.PassTr._.LF
d_LF_68 a0 = ()
-- Once.LinCore.PassTr._.LF∙
d_LF'8729'_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_LF'8729'_70 ~v0 = du_LF'8729'_70
du_LF'8729'_70 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_LF'8729'_70 = coe MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
-- Once.LinCore.PassTr._.LTm
d_LTm_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> ()
d_LTm_72 = erased
-- Once.LinCore.PassTr._.LTy
d_LTy_74 a0 = ()
-- Once.LinCore.PassTr._.Sg
d_Sg_96 a0 = ()
-- Once.LinCore.PassTr._.Sig
d_Sig_100 a0 = ()
-- Once.LinCore.PassTr._.Tm
d_Tm_104 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.PassTr._.scod
d_scod_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.Flat.T_FTy_8
d_scod_402 ~v0 = du_scod_402
du_scod_402 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.Flat.T_FTy_8
du_scod_402 = coe MAlonzo.Code.Once.LinCore.Core.du_scod_698
-- Once.LinCore.PassTr._.sdom
d_sdom_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.Flat.T_FTy_8
d_sdom_404 ~v0 = du_sdom_404
du_sdom_404 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.Flat.T_FTy_8
du_sdom_404 = coe MAlonzo.Code.Once.LinCore.Core.du_sdom_696
-- Once.LinCore.PassTr._.⌜_⌝
d_'8988'_'8989'_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Flat.T_FTy_8 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_'8988'_'8989'_440 ~v0 = du_'8988'_'8989'_440
du_'8988'_'8989'_440 ::
  MAlonzo.Code.Once.LinCore.Flat.T_FTy_8 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_'8988'_'8989'_440
  = coe MAlonzo.Code.Once.LinCore.Core.du_'8988'_'8989'_532
-- Once.LinCore.PassTr._.Sg.cod
d_cod_660 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_cod_660 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_cod_724 (coe v0)
-- Once.LinCore.PassTr._.Sg.dom
d_dom_662 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_dom_662 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_dom_722 (coe v0)
-- Once.LinCore.PassTr._.Sg.env
d_env_664 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_env_664 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_env_720 (coe v0)
-- Once.LinCore.PassTr._.Sg.gr
d_gr_666 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156
d_gr_666 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_gr_718 (coe v0)
-- Once.LinCore.PassTr._.Sg.kd
d_kd_668 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Kd_150
d_kd_668 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_kd_716 (coe v0)
-- Once.LinCore.PassTr._.Sig.info
d_info_672 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)
-- Once.LinCore.PassTr._.Sig.sA
d_sA_674 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_674 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v0)
-- Once.LinCore.PassTr._.Sig.sB
d_sB_676 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_676 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v0)
-- Once.LinCore.PassTr._.IR
d_IR_768 a0 a1 a2 a3 = ()
data T_IR_768
  = C_id_784 |
    C__'8728'__792 MAlonzo.Code.Once.LinCore.Core.T_LTy_178 T_IR_768
                   T_IR_768 |
    C_'10216'_'44'_'10217'_800 T_IR_768 T_IR_768 | C_fst_806 |
    C_snd_812 | C_inl_818 | C_inr_824 | C_case_832 T_IR_768 T_IR_768 |
    C_terminal_836 | C_initial_840 | C_curry_852 T_IR_768 AgdaAny |
    C_apply_860 | C_In_864 | C_out'45'μ_868 | C_Cata_876 T_IR_768 |
    C_Ana_886 T_IR_768 T_BlkIR_774 | C_Out_890 | C_in'45'ν_894 |
    C_Iter_904 T_IR_768 T_BlkIR_774 | C_const_908 AgdaAny |
    C_SigOp_912 MAlonzo.Code.Once.LinCore.Core.T_Sig_680 |
    C_Call_922 Integer MAlonzo.Code.Once.LinCore.Core.T_Gr_156
               MAlonzo.Code.Once.LinCore.Core.T__'8715''91'_'93'__738
-- Once.LinCore.PassTr._.BlkIR
d_BlkIR_774 a0 a1 a2 a3 a4 = ()
data T_BlkIR_774
  = C_i'45'id_926 | C_i'45''8728'_938 T_BlkIR_774 T_BlkIR_774 |
    C_i'45'pair_950 T_BlkIR_774 T_BlkIR_774 | C_i'45'fst_956 |
    C_i'45'snd_962 | C_i'45'inl_968 | C_i'45'inr_974 |
    C_i'45'case_986 T_BlkIR_774 T_BlkIR_774 | C_i'45'term_990 |
    C_i'45'init_994 | C_i'45'curry_1008 | C_i'45'apply_1014 |
    C_i'45'In_1018 | C_i'45'out_1022 | C_i'45'cata_1032 T_BlkIR_774 |
    C_i'45'ana_1044 | C_i'45'Out_1048 | C_i'45'inν_1052 |
    C_i'45'const_1058 | C_i'45'op_1062 | C_i'45'call_1072
-- Once.LinCore.PassTr._.GdIR
d_GdIR_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 -> T_IR_768 -> ()
d_GdIR_780 = erased
-- Once.LinCore.PassTr.dropl
d_dropl_1086 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
d_dropl_1086 ~v0 ~v1 ~v2 v3 = du_dropl_1086 v3
du_dropl_1086 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
du_dropl_1086 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Core.C_lul_882)
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
         (coe MAlonzo.Code.Once.LinCore.Core.C_drop_928)
         (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
-- Once.LinCore.PassTr.k-dropl
d_k'45'dropl_1096 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
d_k'45'dropl_1096 ~v0 ~v1 ~v2 ~v3 = du_k'45'dropl_1096
du_k'45'dropl_1096 :: MAlonzo.Code.Once.LinCore.Core.T_Blk_824
du_k'45'dropl_1096
  = coe
      MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
      (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul_1262)
      (coe
         MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
         (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1308)
         (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
-- Once.LinCore.PassTr.withE
d_withE_1106 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
d_withE_1106 ~v0 v1 v2 ~v3 v4 = du_withE_1106 v1 v2 v4
du_withE_1106 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
du_withE_1106 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.C_blift_1046 v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
            (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
            (coe
               MAlonzo.Code.Once.LinCore.Core.C_bsnd_1066
               (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1088))
            (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
         (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888))
-- Once.LinCore.PassTr.k-withE
d_k'45'withE_1120 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
d_k'45'withE_1120 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'withE_1120 v5
du_k'45'withE_1120 ::
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
du_k'45'withE_1120 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
      (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1438 v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
         (coe
            MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
            (coe
               MAlonzo.Code.Once.LinCore.Core.C_k'45'snd_1462
               (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1490))
            (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
         (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268))
-- Once.LinCore.PassTr.copyIn
d_copyIn_1132 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
d_copyIn_1132 ~v0 v1 v2 ~v3 v4 = du_copyIn_1132 v1 v2 v4
du_copyIn_1132 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
du_copyIn_1132 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.C_blift_1046 v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
            (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
            (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1088)
            (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
         (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888))
-- Once.LinCore.PassTr.k-copyIn
d_k'45'copyIn_1146 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
d_k'45'copyIn_1146 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'copyIn_1146 v5
du_k'45'copyIn_1146 ::
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
du_k'45'copyIn_1146 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
      (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1438 v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
         (coe
            MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
            (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1490)
            (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
         (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268))
-- Once.LinCore.PassTr.mapL
d_mapL_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
d_mapL_1160 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_mapL_1160 v4 v5 v6
du_mapL_1160 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
du_mapL_1160 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.C_Idf_136 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.C_Kone_138
        -> coe MAlonzo.Code.Once.LinCore.Core.C_lid_842
      MAlonzo.Code.Once.LinCore.Core.C_Kzero_140
        -> coe MAlonzo.Code.Once.LinCore.Core.C_lid_842
      MAlonzo.Code.Once.LinCore.Core.C_Kb_142 v3
        -> coe MAlonzo.Code.Once.LinCore.Core.C_lid_842
      MAlonzo.Code.Once.LinCore.Core.C_Kμ_144 v3
        -> coe MAlonzo.Code.Once.LinCore.Core.C_lid_842
      MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_lcase_954
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                (coe
                   MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v3) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.C_linl_936)
                (coe du_mapL_1160 (coe v0) (coe v3) (coe v2)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                (coe
                   MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v4) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.C_linr_944)
                (coe du_mapL_1160 (coe v0) (coe v4) (coe v2)))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
             (coe du_mapL_1160 (coe v0) (coe v3) (coe v2))
             (coe du_mapL_1160 (coe v0) (coe v4) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PassTr.k-mapL
d_k'45'mapL_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
d_k'45'mapL_1200 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7
  = du_k'45'mapL_1200 v5 v7
du_k'45'mapL_1200 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
du_k'45'mapL_1200 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_Idf_136 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.C_Kone_138
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214
      MAlonzo.Code.Once.LinCore.Core.C_Kzero_140
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214
      MAlonzo.Code.Once.LinCore.Core.C_Kb_142 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214
      MAlonzo.Code.Once.LinCore.Core.C_Kμ_144 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214
      MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45'case_1338
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inl_1316)
                (coe du_k'45'mapL_1200 (coe v2) (coe v1)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inr_1324)
                (coe du_k'45'mapL_1200 (coe v3) (coe v1)))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
             (coe du_k'45'mapL_1200 (coe v2) (coe v1))
             (coe du_k'45'mapL_1200 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PassTr.InS
d_InS_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_InS_1228 ~v0 v1 = du_InS_1228 v1
du_InS_1228 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_InS_1228 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.C__'8853't__186
      (coe
         MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.C_Nu_192 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.Core.C_Nu_192 (coe v0))
-- Once.LinCore.PassTr.inco
d_inco_1236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
d_inco_1236 ~v0 ~v1 v2 = du_inco_1236 v2
du_inco_1236 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_814
du_inco_1236 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.C_lcase_954
      (coe
         du_mapL_1160 (coe du_InS_1228 (coe v0)) (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.C_linr_944))
      (coe
         MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
         (coe
            MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.C_Nu_192 (coe v0)))
         (coe
            du_mapL_1160 (coe du_InS_1228 (coe v0)) (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.C_linr_944))
         (coe MAlonzo.Code.Once.LinCore.Core.C_lout_1184))
-- Once.LinCore.PassTr.k-inco
d_k'45'inco_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
d_k'45'inco_1244 ~v0 ~v1 v2 = du_k'45'inco_1244 v2
du_k'45'inco_1244 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_824
du_k'45'inco_1244 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.C_k'45'case_1338
      (coe
         du_k'45'mapL_1200 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inr_1324))
      (coe
         MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
         (coe
            du_k'45'mapL_1200 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inr_1324))
         (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'nout_1586))
-- Once.LinCore.PassTr.tr
d_tr_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> MAlonzo.Code.Once.LinCore.Core.T_Tm_814
d_tr_1254 ~v0 ~v1 v2 v3 v4 = du_tr_1254 v2 v3 v4
du_tr_1254 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> MAlonzo.Code.Once.LinCore.Core.T_Tm_814
du_tr_1254 v0 v1 v2
  = case coe v2 of
      C_id_784 -> coe MAlonzo.Code.Once.LinCore.Core.C_lid_842
      C__'8728'__792 v4 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852 v4
             (coe du_tr_1254 (coe v4) (coe v1) (coe v6))
             (coe du_tr_1254 (coe v0) (coe v4) (coe v7))
      C_'10216'_'44'_'10217'_800 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                       (coe du_tr_1254 (coe v0) (coe v8) (coe v6))
                       (coe du_tr_1254 (coe v0) (coe v9) (coe v7)))
                    (coe MAlonzo.Code.Once.LinCore.Core.C_dup_922)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fst_806
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.C_One_180))
             (coe MAlonzo.Code.Once.LinCore.Core.C_ρl_870)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842)
                (coe MAlonzo.Code.Once.LinCore.Core.C_drop_928))
      C_snd_812
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1))
             (coe MAlonzo.Code.Once.LinCore.Core.C_lul_882)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                (coe MAlonzo.Code.Once.LinCore.Core.C_drop_928)
                (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
      C_inl_818 -> coe MAlonzo.Code.Once.LinCore.Core.C_linl_936
      C_inr_824 -> coe MAlonzo.Code.Once.LinCore.Core.C_linr_944
      C_case_832 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_lcase_954
                    (coe du_tr_1254 (coe v8) (coe v1) (coe v6))
                    (coe du_tr_1254 (coe v9) (coe v1) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_terminal_836 -> coe MAlonzo.Code.Once.LinCore.Core.C_drop_928
      C_initial_840 -> coe MAlonzo.Code.Once.LinCore.Core.C_lzero_960
      C_curry_852 v7 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v9 v10 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_llamω_1128
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v11))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C_blift_1046
                          (coe
                             du_tr_1254
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v11))
                             (coe v12) (coe v7)))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                             (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v11))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                             (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1088)
                             (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
                          (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888)))
                    (coe
                       du_tr'45'gd_1278 (coe v10) (coe v0) (coe v11) (coe v12) (coe v7)
                       (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_apply_860
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v8 v9 v10 v11
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C_Fn_190
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_many_154) (coe v9) (coe v10)
                                 (coe v1))
                              (coe v1))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.Core.C_lul_882)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_drop_928)
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842)))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C_lend_1038
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C_bsnd_1066
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_bev_1146)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_In_864 -> coe MAlonzo.Code.Once.LinCore.Core.C_lIn_976
      C_out'45'μ_868 -> coe MAlonzo.Code.Once.LinCore.Core.C_lOutμ_982
      C_Cata_876 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.C_μt_194 v9
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v7) (coe v1))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.Core.C_lul_882)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_drop_928)
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842)))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C_lend_1038
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C_lcata_996 v9
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                    (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v7))
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_owns_778)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v7)
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.du_algF_806 (coe v9)
                                             (coe MAlonzo.Code.Once.LinCore.Core.C_owns_778))
                                          (coe v1)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C_blift_1046
                                       (coe
                                          du_tr_1254
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v7)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                                (coe v9) (coe v1)))
                                          (coe v1) (coe v6)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.du_algF_806 (coe v9)
                                                (coe MAlonzo.Code.Once.LinCore.Core.C_owns_778))
                                             (coe v1)))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.C_bsnd_1066
                                             (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1088))
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
                                       (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888)))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Ana_886 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.C_Nu_192 v10
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C_Fn_190
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_many_154)
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_act_158) (coe v9)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v10)
                                    (coe v9)))
                              (coe v9))
                           (coe MAlonzo.Code.Once.LinCore.Core.C_lunf_1178)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C_llamω_1128
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852 v0
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C_blift_1046
                                       (coe
                                          du_tr_1254 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                             (coe v10) (coe v9))
                                          (coe v6)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v9))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1088)
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
                                       (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888)))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1438
                                       (coe
                                          du_tr'45'blk_1264 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                             (coe v10) (coe v9))
                                          (coe v6) (coe v7)))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1490)
                                          (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
                                       (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268))))
                              (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Out_890 -> coe MAlonzo.Code.Once.LinCore.Core.C_lout_1184
      C_in'45'ν_894
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C_Nu_192 v4
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C_Fn_190
                          (coe MAlonzo.Code.Once.LinCore.Core.C_many_154)
                          (coe MAlonzo.Code.Once.LinCore.Core.C_act_158)
                          (coe du_InS_1228 (coe v4))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v4)
                             (coe du_InS_1228 (coe v4))))
                       (coe du_InS_1228 (coe v4)))
                    (coe MAlonzo.Code.Once.LinCore.Core.C_lunf_1178)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                          (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v4) (coe v1)))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C_llamω_1128
                             (coe du_inco_1236 (coe v4)) (coe du_k'45'inco_1244 (coe v4)))
                          (coe MAlonzo.Code.Once.LinCore.Core.C_linl_936))
                       (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Iter_904 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v8) (coe v1))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                          (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1))
                       (coe MAlonzo.Code.Once.LinCore.Core.C_lul_882)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                          (coe MAlonzo.Code.Once.LinCore.Core.C_drop_928)
                          (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842)))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C_lend_1038
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C_liter_1206
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852 v0
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.C_blift_1046
                                (coe
                                   du_tr_1254 (coe v0)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v1)
                                      (coe v9))
                                   (coe v6)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                   (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v9))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.C_bsnd_1066
                                      (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1088))
                                   (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
                                (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1438
                                (coe
                                   du_tr'45'blk_1264 (coe v0)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v1)
                                      (coe v9))
                                   (coe v6) (coe v7)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.C_k'45'snd_1462
                                      (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1490))
                                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
                                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_const_908 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_lconst_1190 v4
      C_SigOp_912 v3 -> coe MAlonzo.Code.Once.LinCore.Core.C_lop_1196 v3
      C_Call_922 v3 v4 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C_Ct_188 (coe v3)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_One_180))
                (coe v0))
             (coe MAlonzo.Code.Once.LinCore.Core.C_lapp_1028 v4 v7)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                      (coe MAlonzo.Code.Once.LinCore.Core.C_Idf_136)
                      (coe MAlonzo.Code.Once.LinCore.Core.C_One_180))
                   (coe v0))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8855'l__864
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.C_lclo_1014
                      (coe MAlonzo.Code.Once.LinCore.Core.C_Idf_136) v3
                      (coe MAlonzo.Code.Once.LinCore.Core.C_once_152) v4
                      (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) v0 v1 v7)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_lid_842))
                (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_888))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PassTr.tr-blk
d_tr'45'blk_1264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> T_BlkIR_774 -> MAlonzo.Code.Once.LinCore.Core.T_Blk_824
d_tr'45'blk_1264 ~v0 ~v1 v2 v3 v4 v5
  = du_tr'45'blk_1264 v2 v3 v4 v5
du_tr'45'blk_1264 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> T_BlkIR_774 -> MAlonzo.Code.Once.LinCore.Core.T_Blk_824
du_tr'45'blk_1264 v0 v1 v2 v3
  = case coe v3 of
      C_i'45'id_926 -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214
      C_i'45''8728'_938 v9 v10
        -> case coe v2 of
             C__'8728'__792 v12 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                    (coe du_tr'45'blk_1264 (coe v12) (coe v1) (coe v14) (coe v9))
                    (coe du_tr'45'blk_1264 (coe v0) (coe v12) (coe v15) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'pair_950 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> case coe v2 of
                    C_'10216'_'44'_'10217'_800 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                              (coe du_tr'45'blk_1264 (coe v0) (coe v11) (coe v16) (coe v9))
                              (coe du_tr'45'blk_1264 (coe v0) (coe v12) (coe v17) (coe v10)))
                           (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'dup_1302)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'fst_956
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'ρ_1250)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214)
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1308))
      C_i'45'snd_962
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul_1262)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1308)
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
      C_i'45'inl_968
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inl_1316
      C_i'45'inr_974
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inr_1324
      C_i'45'case_986 v9 v10
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v11 v12
               -> case coe v2 of
                    C_case_832 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C_k'45'case_1338
                           (coe du_tr'45'blk_1264 (coe v11) (coe v1) (coe v16) (coe v9))
                           (coe du_tr'45'blk_1264 (coe v12) (coe v1) (coe v17) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'term_990
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1308
      C_i'45'init_994
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'zero_1344
      C_i'45'curry_1008
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lamω_1534
      C_i'45'apply_1014
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul_1262)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1308)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45'lend_1428
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C_k'45'snd_1462
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'bev_1548)))
      C_i'45'In_1018 -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'in_1360
      C_i'45'out_1022
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'out_1366
      C_i'45'cata_1032 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.C_μt_194 v11
                      -> case coe v2 of
                           C_Cata_876 v15
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                     (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul_1262)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                                        (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1308)
                                        (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214)))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.C_k'45'lend_1428
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.C_k'45'cata_1382
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1438
                                              (coe
                                                 du_tr'45'blk_1264
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                                    (coe v9)
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.du_algF_806
                                                          (coe v11)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Core.C_owns_778))
                                                       (coe v1)))
                                                 (coe v1) (coe v15) (coe v8)))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.C_k'45'snd_1462
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1490))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268)))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_i'45'ana_1044
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'unf_1580)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lamω_1534)
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
      C_i'45'Out_1048
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'nout_1586
      C_i'45'inν_1052
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'unf_1580)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lamω_1534)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inl_1316))
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268))
      C_i'45'const_1058
        -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'const_1594
      C_i'45'op_1062 -> coe MAlonzo.Code.Once.LinCore.Core.C_k'45'op_1600
      C_i'45'call_1072
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'app_1416)
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'clo_1402)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PassTr.tr-gd
d_tr'45'gd_1278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> AgdaAny -> AgdaAny
d_tr'45'gd_1278 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_tr'45'gd_1278 v1 v3 v4 v5 v6 v7
du_tr'45'gd_1278 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> AgdaAny -> AgdaAny
du_tr'45'gd_1278 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_act_158
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1438
                (coe
                   du_tr'45'blk_1264
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v2))
                   (coe v3) (coe v4) (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1244
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1490)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1214))
                (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1268))
      MAlonzo.Code.Once.LinCore.Core.C_eff_160
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PassTr.Prog
d_Prog_1342 a0 a1 = ()
data T_Prog_1342
  = C_ε_1344 | C__'9657'_'8739'__1356 T_Prog_1342 T_IR_768 AgdaAny
-- Once.LinCore.PassTr.tr-def
d_tr'45'def_1368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> AgdaAny -> AgdaAny
d_tr'45'def_1368 ~v0 v1 ~v2 v3 v4 v5 v6
  = du_tr'45'def_1368 v1 v3 v4 v5 v6
du_tr'45'def_1368 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_IR_768 -> AgdaAny -> AgdaAny
du_tr'45'def_1368 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_act_158
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1228
             (coe du_tr'45'blk_1264 (coe v1) (coe v2) (coe v3) (coe v4))
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul_1262)
      MAlonzo.Code.Once.LinCore.Core.C_eff_160
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PassTr.trP
d_trP_1374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  T_Prog_1342 -> MAlonzo.Code.Once.LinCore.Core.T_Defs_2548
d_trP_1374 ~v0 v1 v2 = du_trP_1374 v1 v2
du_trP_1374 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  T_Prog_1342 -> MAlonzo.Code.Once.LinCore.Core.T_Defs_2548
du_trP_1374 v0 v1
  = case coe v1 of
      C_ε_1344 -> coe MAlonzo.Code.Once.LinCore.Core.C_ε_2550
      C__'9657'_'8739'__1356 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'9656'__732 v9 v10
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.C_sg_726 v11 v12 v13 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C__'9656'__2556
                           (coe du_trP_1374 (coe v9) (coe v6))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.C_b1_2534
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8728'l__852 v14
                                 (coe du_tr_1254 (coe v14) (coe v15) (coe v7))
                                 (coe MAlonzo.Code.Once.LinCore.Core.C_lul_882))
                              (coe
                                 du_tr'45'def_1368 (coe v12) (coe v14) (coe v15) (coe v7) (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
