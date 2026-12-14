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

module MAlonzo.Code.Once.LinCore.Bridge.IR.Translate where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CanonicalName
import qualified MAlonzo.Code.Once.Denotation.Program
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.IRTy
import qualified MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Float.Decimal
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Bridge.IR.Translate._._∋[_]_
d__'8715''91'_'93'__14 a0 a1 a2 a3 = ()
-- Once.LinCore.Bridge.IR.Translate._.Cx
d_Cx_44 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Gr
d_Gr_56 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Kd
d_Kd_64 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.LF
d_LF_72 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.LF∙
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
-- Once.LinCore.Bridge.IR.Translate._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Sg
d_Sg_100 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.flat
d_flat_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_flat_168 ~v0 = du_flat_168
du_flat_168 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_flat_168 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_flat_608
-- Once.LinCore.Bridge.IR.Translate._.⌜_⌝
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
-- Once.LinCore.Bridge.IR.Translate._.Sg.cod
d_cod_662 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_662 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.dom
d_dom_664 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_664 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.env
d_env_666 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_666 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.gr
d_gr_668 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_668 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.kd
d_kd_670 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_670 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sig.info
d_info_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sig.sA
d_sA_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sig.sB
d_sB_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Bridge.IR.Translate.P.BlkIR
d_BlkIR_772 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.IR.Translate.P.GdIR
d_GdIR_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 -> ()
d_GdIR_778 = erased
-- Once.LinCore.Bridge.IR.Translate.P.IR
d_IR_780 a0 a1 a2 a3 = ()
-- Once.LinCore.Bridge.IR.Translate.P.InS
d_InS_784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_InS_784 ~v0 = du_InS_784
du_InS_784 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_InS_784
  = coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_InS_1230
-- Once.LinCore.Bridge.IR.Translate.P.Prog
d_Prog_790 a0 a1 = ()
-- Once.LinCore.Bridge.IR.Translate.P.copyIn
d_copyIn_800 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_copyIn_800 ~v0 v1 v2 ~v3 v4 = du_copyIn_800 v1 v2 v4
du_copyIn_800 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_copyIn_800 v0 v1 v2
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
-- Once.LinCore.Bridge.IR.Translate.P.dropl
d_dropl_804 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_dropl_804 ~v0 ~v1 ~v2 v3 = du_dropl_804 v3
du_dropl_804 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_dropl_804 v0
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
-- Once.LinCore.Bridge.IR.Translate.P.inco
d_inco_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_inco_854 ~v0 = du_inco_854
du_inco_854 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_inco_854 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_inco_1238 v1
-- Once.LinCore.Bridge.IR.Translate.P.k-copyIn
d_k'45'copyIn_862 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'copyIn_862 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'copyIn_862 v5
du_k'45'copyIn_862 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'copyIn_862 v0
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
-- Once.LinCore.Bridge.IR.Translate.P.k-dropl
d_k'45'dropl_864 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'dropl_864 ~v0 ~v1 ~v2 ~v3 = du_k'45'dropl_864
du_k'45'dropl_864 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'dropl_864
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
-- Once.LinCore.Bridge.IR.Translate.P.k-inco
d_k'45'inco_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'inco_866 ~v0 = du_k'45'inco_866
du_k'45'inco_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'inco_866 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_k'45'inco_1246 v1
-- Once.LinCore.Bridge.IR.Translate.P.k-mapL
d_k'45'mapL_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'mapL_868 ~v0 = du_k'45'mapL_868
du_k'45'mapL_868 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'mapL_868 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_k'45'mapL_1202 v4
      v6
-- Once.LinCore.Bridge.IR.Translate.P.k-withE
d_k'45'withE_870 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'withE_870 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'withE_870 v5
du_k'45'withE_870 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'withE_870 v0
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
-- Once.LinCore.Bridge.IR.Translate.P.mapL
d_mapL_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mapL_872 ~v0 = du_mapL_872
du_mapL_872 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mapL_872 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_mapL_1162 v3 v4
      v5
-- Once.LinCore.Bridge.IR.Translate.P.tr
d_tr_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_tr_880 ~v0 = du_tr_880
du_tr_880 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_tr_880 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr_1256 v1 v2 v3
-- Once.LinCore.Bridge.IR.Translate.P.tr-blk
d_tr'45'blk_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_tr'45'blk_882 ~v0 = du_tr'45'blk_882
du_tr'45'blk_882 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_tr'45'blk_882 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr'45'blk_1266 v1
      v2 v3 v4
-- Once.LinCore.Bridge.IR.Translate.P.tr-def
d_tr'45'def_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  AgdaAny -> AgdaAny
d_tr'45'def_884 ~v0 = du_tr'45'def_884
du_tr'45'def_884 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  AgdaAny -> AgdaAny
du_tr'45'def_884 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr'45'def_1370 v0
      v2 v3 v4 v5
-- Once.LinCore.Bridge.IR.Translate.P.tr-gd
d_tr'45'gd_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  AgdaAny -> AgdaAny
d_tr'45'gd_886 ~v0 = du_tr'45'gd_886
du_tr'45'gd_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  AgdaAny -> AgdaAny
du_tr'45'gd_886 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr'45'gd_1280 v0
      v2 v3 v4 v5 v6
-- Once.LinCore.Bridge.IR.Translate.P.trP
d_trP_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1344 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522
d_trP_888 ~v0 = du_trP_888
du_trP_888 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1344 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522
du_trP_888
  = coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_trP_1376
-- Once.LinCore.Bridge.IR.Translate.P.withE
d_withE_890 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_withE_890 ~v0 v1 v2 ~v3 v4 = du_withE_890 v1 v2 v4
du_withE_890 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_withE_890 v0 v1 v2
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
-- Once.LinCore.Bridge.IR.Translate.grade
d_grade_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_grade_992 ~v0 v1 = du_grade_992 v1
du_grade_992 ::
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
du_grade_992 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Grade.C_fin_42 v1
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Grade.C_eff_44
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.⟪_⟫
d_'10218'_'10219'_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'10218'_'10219'_994 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.IRTy.C_Unit_16
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
      MAlonzo.Code.Once.IRTy.C_Void_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
      MAlonzo.Code.Once.IRTy.C__'42'__20 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
             (coe d_'10218'_'10219'_994 (coe v0) (coe v2))
             (coe d_'10218'_'10219'_994 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'43'__22 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
             (coe d_'10218'_'10219'_994 (coe v0) (coe v2))
             (coe d_'10218'_'10219'_994 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
             (coe du_grade_992 (coe v3))
             (coe d_'10218'_'10219'_994 (coe v0) (coe v2))
             (coe d_'10218'_'10219'_994 (coe v0) (coe v4))
      MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
             (coe d_lf_996 (coe v0) (coe v2))
      MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194
             (coe d_lf_996 (coe v0) (coe v2))
      MAlonzo.Code.Once.IRTy.C_Int_30
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
      MAlonzo.Code.Once.IRTy.C_Float_32
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.lf
d_lf_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRFunctor_4 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_lf_996 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.IRTy.C_K_8 v2 -> coe d_lfK_998 (coe v0) (coe v2)
      MAlonzo.Code.Once.IRTy.C_Id_10
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
      MAlonzo.Code.Once.IRTy.C__'8853'__12 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
             (coe d_lf_996 (coe v0) (coe v2)) (coe d_lf_996 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'8855'__14 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
             (coe d_lf_996 (coe v0) (coe v2)) (coe d_lf_996 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.lfK
d_lfK_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_lfK_998 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.IRTy.C_Unit_16
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
      MAlonzo.Code.Once.IRTy.C_Void_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      MAlonzo.Code.Once.IRTy.C__'42'__20 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
             (coe d_lfK_998 (coe v0) (coe v2)) (coe d_lfK_998 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'43'__22 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
             (coe d_lfK_998 (coe v0) (coe v2)) (coe d_lfK_998 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v2 v3 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146
             (coe d_lf_996 (coe v0) (coe v2))
      MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      MAlonzo.Code.Once.IRTy.C_Int_30
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
      MAlonzo.Code.Once.IRTy.C_Float_32
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.⟪⟫-K
d_'10218''10219''45'K_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IsBaseTypeI_110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'10218''10219''45'K_1042 = erased
-- Once.LinCore.Bridge.IR.Translate.⟪⟫-TI
d_'10218''10219''45'TI_1068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRFunctor_4 ->
  MAlonzo.Code.Once.IRTy.T_WellFormedFI_132 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'10218''10219''45'TI_1068 = erased
-- Once.LinCore.Bridge.IR.Translate.⟪⌊⌋⟫-flat
d_'10218''8970''8971''10219''45'flat_1092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'10218''8970''8971''10219''45'flat_1092 = erased
-- Once.LinCore.Bridge.IR.Translate.blk?
d_blk'63'_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_776
d_blk'63'_1110 ~v0 ~v1 v2 v3 v4 = du_blk'63'_1110 v2 v3 v4
du_blk'63'_1110 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_776
du_blk'63'_1110 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_id_786
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'id_928)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__794 v4 v6 v7
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe du_blk'63'_1110 (coe v4) (coe v1) (coe v6))
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe du_blk'63'_1110 (coe v0) (coe v4) (coe v7))
                     (coe
                        (\ v9 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45''8728'_940 v8
                                v9)))))
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_'10216'_'44'_'10217'_802 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_blk'63'_1110 (coe v0) (coe v8) (coe v6))
                    (coe
                       (\ v10 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_blk'63'_1110 (coe v0) (coe v9) (coe v7))
                            (coe
                               (\ v11 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'pair_952
                                       v10 v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_fst_808
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'fst_958)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_snd_814
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'snd_964)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inl_820
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'inl_970)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inr_826
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'inr_976)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_case_834 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_blk'63'_1110 (coe v8) (coe v1) (coe v6))
                    (coe
                       (\ v10 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_blk'63'_1110 (coe v9) (coe v1) (coe v7))
                            (coe
                               (\ v11 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'case_988
                                       v10 v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_terminal_838
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'term_992)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_initial_842
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'init_996)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_curry_854 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'curry_1010)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_apply_862
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v8 v9 v10 v11
                      -> case coe v9 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'apply_1016)
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_In_866
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'In_1020)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_out'45'μ_870
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'out_1024)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Cata_878 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              du_blk'63'_1110
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                                    (coe v1)))
                              (coe v1) (coe v6))
                           (coe
                              (\ v10 ->
                                 coe
                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'cata_1034
                                      v10)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Ana_888 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'ana_1046)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Out_892
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'Out_1050)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_in'45'ν_896
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'inν_1054)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Iter_906 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_const_910 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'const_1060)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_SigOp_914 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'op_1064)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Call_924 v3 v4 v7
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'call_1074)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.gd?
d_gd'63'_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  Maybe AgdaAny
d_gd'63'_1184 ~v0 ~v1 v2 v3 v4 v5 = du_gd'63'_1184 v2 v3 v4 v5
du_gd'63'_1184 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  Maybe AgdaAny
du_gd'63'_1184 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe du_blk'63'_1110 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Hit
d_Hit_1196 a0 a1 a2 a3 = ()
data T_Hit_1196
  = C_hit_1216 Integer MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
               MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740
-- Once.LinCore.Bridge.IR.Translate.Hit.l
d_l_1210 :: T_Hit_1196 -> Integer
d_l_1210 v0
  = case coe v0 of
      C_hit_1216 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Hit.g
d_g_1212 ::
  T_Hit_1196 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_g_1212 v0
  = case coe v0 of
      C_hit_1216 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Hit.p
d_p_1214 ::
  T_Hit_1196 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740
d_p_1214 v0
  = case coe v0 of
      C_hit_1216 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Resolver
d_Resolver_1218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 -> ()
d_Resolver_1218 = erased
-- Once.LinCore.Bridge.IR.Translate.unlinked-i
d_unlinked'45'i_1226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_unlinked'45'i_1226 ~v0 = du_unlinked'45'i_1226
du_unlinked'45'i_1226 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
du_unlinked'45'i_1226
  = coe
      MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124
      (coe
         MAlonzo.Code.Once.Spec.Name.C_canonical_12
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe ("Generators" :: Data.Text.Text))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe ("unlinked" :: Data.Text.Text))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe MAlonzo.Code.Once.SigOp.Info.C_haltsV_94)
      (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94)
      (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96)
-- Once.LinCore.Bridge.IR.Translate.unlinked
d_unlinked_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
d_unlinked_1234 ~v0 ~v1 ~v2 ~v3 = du_unlinked_1234
du_unlinked_1234 ::
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
du_unlinked_1234
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__794
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184)
      (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_initial_842)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__794
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696
                  (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18)
                  (coe MAlonzo.Code.Once.Spec.Type.C_Void_20)
                  (coe du_unlinked'45'i_1226))))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_SigOp_914
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696
               (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18)
               (coe MAlonzo.Code.Once.Spec.Type.C_Void_20)
               (coe du_unlinked'45'i_1226)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_terminal_838))
-- Once.LinCore.Bridge.IR.Translate.callAt
d_callAt_1242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  Maybe T_Hit_1196 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
d_callAt_1242 ~v0 ~v1 ~v2 ~v3 v4 = du_callAt_1242 v4
du_callAt_1242 ::
  Maybe T_Hit_1196 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
du_callAt_1242 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_hit_1216 v2 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Call_924 v2 v3 v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe du_unlinked_1234)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate._.trI
d_trI_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
d_trI_1260 v0 ~v1 v2 v3 v4 v5 = du_trI_1260 v0 v2 v3 v4 v5
du_trI_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
du_trI_1260 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.IR.C_id_20
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_id_786)
      MAlonzo.Code.Once.IR.C__'8728'__28 v6 v8 v9
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe du_trI_1260 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8))
             (coe
                (\ v10 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe du_trI_1260 (coe v0) (coe v1) (coe v2) (coe v6) (coe v9))
                     (coe
                        (\ v11 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__794
                                (d_'10218'_'10219'_994 (coe v0) (coe v6)) v10 v11)))))
      MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_trI_1260 (coe v0) (coe v1) (coe v2) (coe v10) (coe v8))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_trI_1260 (coe v0) (coe v1) (coe v2) (coe v11) (coe v9))
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_'10216'_'44'_'10217'_802
                                       v12 v13)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_fst_42
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_fst_808)
      MAlonzo.Code.Once.IR.C_snd_48
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_snd_814)
      MAlonzo.Code.Once.IR.C_inl_54
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inl_820)
      MAlonzo.Code.Once.IR.C_inr_60
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inr_826)
      MAlonzo.Code.Once.IR.C_case_68 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'43'__22 v10 v11
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_trI_1260 (coe v0) (coe v1) (coe v10) (coe v3) (coe v8))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_trI_1260 (coe v0) (coe v1) (coe v11) (coe v3) (coe v9))
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_case_834 v12
                                       v13)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_terminal_72
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_terminal_838)
      MAlonzo.Code.Once.IR.C_initial_76
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_initial_842)
      MAlonzo.Code.Once.IR.C_curry_86 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v10 v11 v12
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe
                       du_trI_1260 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v2) (coe v10))
                       (coe v12) (coe v9))
                    (coe
                       (\ v13 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe
                               du_gd'63'_1184
                               (coe
                                  d_'10218'_'10219'_994 (coe v0)
                                  (coe MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v2) (coe v10)))
                               (coe d_'10218'_'10219'_994 (coe v0) (coe v12))
                               (coe du_grade_992 (coe v11)) (coe v13))
                            (coe
                               (\ v14 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_curry_854
                                       v13 v14)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_apply_94
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_apply_862)
      MAlonzo.Code.Once.IR.C_In_98 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_In_866)
      MAlonzo.Code.Once.IR.C_out'45'μ_102 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_out'45'μ_870)
      MAlonzo.Code.Once.IR.C_Cata_110 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v11 of
                    MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v12
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              du_trI_1260 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v10)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                    (coe v3)))
                              (coe v3) (coe v9))
                           (coe
                              (\ v13 ->
                                 coe
                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Cata_878
                                      v13)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Out_114 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Out_892)
      MAlonzo.Code.Once.IR.C_in'45'ν_118 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_in'45'ν_896)
      MAlonzo.Code.Once.IR.C_Ana_126 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v3 of
                    MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v12
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              du_trI_1260 (coe v0) (coe v1) (coe v2)
                              (coe
                                 MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12) (coe v11))
                              (coe v9))
                           (coe
                              (\ v13 ->
                                 coe
                                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                   (coe
                                      du_blk'63'_1110
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe d_'10218'_'10219'_994 (coe v0) (coe v10))
                                         (coe d_'10218'_'10219'_994 (coe v0) (coe v11)))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe d_lf_996 (coe v0) (coe v12))
                                         (coe d_'10218'_'10219'_994 (coe v0) (coe v11)))
                                      (coe v13))
                                   (coe
                                      (\ v14 ->
                                         coe
                                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Ana_888
                                              v13 v14)))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Iter_134 v8
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v9 v10
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe
                       du_trI_1260 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.IRTy.C__'43'__22 (coe v3) (coe v10))
                       (coe v8))
                    (coe
                       (\ v11 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe
                               du_blk'63'_1110 (coe d_'10218'_'10219'_994 (coe v0) (coe v2))
                               (coe
                                  d_'10218'_'10219'_994 (coe v0)
                                  (coe MAlonzo.Code.Once.IRTy.C__'43'__22 (coe v3) (coe v10)))
                               (coe v11))
                            (coe
                               (\ v12 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Iter_906 v11
                                       v12)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_const_138 v6 v7
        -> coe
             seq (coe v6)
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_const_910 v7))
      MAlonzo.Code.Once.IR.C_SigOp_144 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_SigOp_914
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 (coe v5) (coe v6)
                   (coe v7)))
      MAlonzo.Code.Once.IR.C_Call_150 v7
        -> coe du_callAt_1242 (coe v1 v7 v2 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.TrProg
d_TrProg_1374 a0 = ()
data T_TrProg_1374
  = C_trProg_1388 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1344
                  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
                   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
                   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196)
-- Once.LinCore.Bridge.IR.Translate.TrProg.Γ
d_Γ_1382 ::
  T_TrProg_1374 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
d_Γ_1382 v0
  = case coe v0 of
      C_trProg_1388 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.TrProg.prog
d_prog_1384 ::
  T_TrProg_1374 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1344
d_prog_1384 v0
  = case coe v0 of
      C_trProg_1388 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.TrProg.rs
d_rs_1386 ::
  T_TrProg_1374 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196
d_rs_1386 v0
  = case coe v0 of
      C_trProg_1388 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.weaken
d_weaken_1398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Hit_1196 -> T_Hit_1196
d_weaken_1398 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_weaken_1398 v5
du_weaken_1398 :: T_Hit_1196 -> T_Hit_1196
du_weaken_1398 v0
  = case coe v0 of
      C_hit_1216 v1 v2 v3
        -> coe
             C_hit_1216 (coe v1) (coe v2)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_there_756 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.extend-at
d_extend'45'at_1418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_Hit_1196
d_extend'45'at_1418 ~v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_extend'45'at_1418 v1 v2 v3 v5 v6 v7 v8 v9 v10
du_extend'45'at_1418 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_Hit_1196
du_extend'45'at_1418 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v9 v10
        -> if coe v9
             then coe
                    seq (coe v10)
                    (case coe v7 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v11 v12
                         -> if coe v11
                              then coe
                                     seq (coe v12)
                                     (case coe v8 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v13 v14
                                          -> if coe v13
                                               then coe
                                                      seq (coe v14)
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                         (coe
                                                            C_hit_1216
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_len_736
                                                               (coe v0))
                                                            (coe v1)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_here_746)))
                                               else coe
                                                      seq (coe v14)
                                                      (coe
                                                         MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                         (coe du_weaken_1398) (coe v2 v3 v4 v5))
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                              else coe
                                     seq (coe v12)
                                     (coe
                                        MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe du_weaken_1398)
                                        (coe v2 v3 v4 v5))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe
                    seq (coe v10)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe du_weaken_1398)
                       (coe v2 v3 v4 v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.extend
d_extend_1484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196
d_extend_1484 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_extend_1484 v1 v2 v3 v4 v5 v6 v7
du_extend_1484 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196
du_extend_1484 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_extend'45'at_1418 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      (coe v6)
      (coe
         MAlonzo.Code.Once.CanonicalName.d__'8799''7580'__4
         (coe MAlonzo.Code.Once.Denotation.Program.d_fname_16 (coe v3))
         (coe v4))
      (coe
         MAlonzo.Code.Once.IRTy.d__'8799'IRTy__232
         (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v3))
         (coe v5))
      (coe
         MAlonzo.Code.Once.IRTy.d__'8799'IRTy__232
         (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v3))
         (coe v6))
-- Once.LinCore.Bridge.IR.Translate.entry-at
d_entry'45'at_1504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1344 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_776 ->
  T_TrProg_1374
d_entry'45'at_1504 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             C_trProg_1388
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe
                      d_'10218'_'10219'_994 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v4)))
                   (coe
                      d_'10218'_'10219'_994 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v4)))))
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'9657'_'8739'__1358
                v2 v5 v7)
             (coe
                du_extend_1484 (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160) (coe v3)
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_trProg_1388
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe
                      d_'10218'_'10219'_994 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v4)))
                   (coe
                      d_'10218'_'10219'_994 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v4)))))
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'9657'_'8739'__1358
                v2 v5 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
             (coe
                du_extend_1484 (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162) (coe v3)
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.entry
d_entry_1528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1344 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  T_TrProg_1374
d_entry_1528 v0 v1 v2 v3 v4 v5
  = coe
      d_entry'45'at_1504 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5)
      (coe
         du_blk'63'_1110
         (coe
            d_'10218'_'10219'_994 (coe v0)
            (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v4)))
         (coe
            d_'10218'_'10219'_994 (coe v0)
            (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v4)))
         (coe v5))
-- Once.LinCore.Bridge.IR.Translate._.Tr
d_Tr_1550 a0 a1 a2 a3 a4 a5 a6 = ()
data T_Tr_1550
  = C_t'45'id_1554 | C_t'45''8728'_1570 T_Tr_1550 T_Tr_1550 |
    C_t'45'pair_1586 T_Tr_1550 T_Tr_1550 | C_t'45'fst_1592 |
    C_t'45'snd_1598 | C_t'45'inl_1604 | C_t'45'inr_1610 |
    C_t'45'case_1626 T_Tr_1550 T_Tr_1550 | C_t'45'term_1630 |
    C_t'45'init_1634 | C_t'45'curry_1650 T_Tr_1550 |
    C_t'45'apply_1658 | C_t'45'In_1666 | C_t'45'out_1674 |
    C_t'45'cata_1690 MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
                     T_Tr_1550 |
    C_t'45'Out_1698 | C_t'45'inν_1706 |
    C_t'45'ana_1724 MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770
                    T_Tr_1550 |
    C_t'45'iter_1738 T_Tr_1550 | C_t'45'int_1742 | C_t'45'float_1746 |
    C_t'45'op_1754 | C_t'45'hit_1768 | C_t'45'miss_1776
-- Once.LinCore.Bridge.IR.Translate._.bind-just
d_bind'45'just_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  () ->
  () ->
  Maybe AgdaAny ->
  (AgdaAny -> Maybe AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bind'45'just_1790 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8
  = du_bind'45'just_1790 v5 v8
du_bind'45'just_1790 ::
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bind'45'just_1790 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate._.trI-Tr
d_trI'45'Tr_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Tr_1550
d_trI'45'Tr_1804 v0 ~v1 v2 v3 v4 v5 ~v6 ~v7
  = du_trI'45'Tr_1804 v0 v2 v3 v4 v5
du_trI'45'Tr_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 -> T_Tr_1550
du_trI'45'Tr_1804 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.IR.C_id_20 -> coe C_t'45'id_1554
      MAlonzo.Code.Once.IR.C__'8728'__28 v6 v8 v9
        -> coe
             C_t'45''8728'_1570
             (coe
                du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8))
             (coe
                du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v2) (coe v6) (coe v9))
      MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> coe
                    C_t'45'pair_1586
                    (coe
                       du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v2) (coe v10) (coe v8))
                    (coe
                       du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v2) (coe v11) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_fst_42 -> coe C_t'45'fst_1592
      MAlonzo.Code.Once.IR.C_snd_48 -> coe C_t'45'snd_1598
      MAlonzo.Code.Once.IR.C_inl_54 -> coe C_t'45'inl_1604
      MAlonzo.Code.Once.IR.C_inr_60 -> coe C_t'45'inr_1610
      MAlonzo.Code.Once.IR.C_case_68 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'43'__22 v10 v11
               -> coe
                    C_t'45'case_1626
                    (coe
                       du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v10) (coe v3) (coe v8))
                    (coe
                       du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v11) (coe v3) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_terminal_72 -> coe C_t'45'term_1630
      MAlonzo.Code.Once.IR.C_initial_76 -> coe C_t'45'init_1634
      MAlonzo.Code.Once.IR.C_curry_86 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v10 v11 v12
               -> coe
                    C_t'45'curry_1650
                    (coe
                       du_trI'45'Tr_1804 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v2) (coe v10))
                       (coe v12) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_apply_94 -> coe C_t'45'apply_1658
      MAlonzo.Code.Once.IR.C_In_98 v6 -> coe C_t'45'In_1666
      MAlonzo.Code.Once.IR.C_out'45'μ_102 v6 -> coe C_t'45'out_1674
      MAlonzo.Code.Once.IR.C_Cata_110 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v11 of
                    MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v12
                      -> coe
                           C_t'45'cata_1690
                           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe
                                 du_bind'45'just_1790
                                 (coe
                                    du_trI_1260 (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v10)
                                       (coe
                                          MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                          (coe v3)))
                                    (coe v3) (coe v9))
                                 erased))
                           (coe
                              du_trI'45'Tr_1804 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v10)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                    (coe v3)))
                              (coe v3) (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Out_114 v6 -> coe C_t'45'Out_1698
      MAlonzo.Code.Once.IR.C_in'45'ν_118 v6 -> coe C_t'45'inν_1706
      MAlonzo.Code.Once.IR.C_Ana_126 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v3 of
                    MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v12
                      -> coe
                           C_t'45'ana_1724
                           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe
                                 du_bind'45'just_1790
                                 (coe
                                    du_trI_1260 (coe v0) (coe v1) (coe v2)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                       (coe v11))
                                    (coe v9))
                                 erased))
                           (coe
                              du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v2)
                              (coe
                                 MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12) (coe v11))
                              (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Iter_134 v8
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v9 v10
               -> coe
                    C_t'45'iter_1738
                    (coe
                       du_trI'45'Tr_1804 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.IRTy.C__'43'__22 (coe v3) (coe v10))
                       (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_const_138 v6 v7
        -> case coe v6 of
             MAlonzo.Code.Once.IRTy.C_fits'45'int_516 -> coe C_t'45'int_1742
             MAlonzo.Code.Once.IRTy.C_fits'45'float_518 -> coe C_t'45'float_1746
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_SigOp_144 v5 v6 v7 -> coe C_t'45'op_1754
      MAlonzo.Code.Once.IR.C_Call_150 v7
        -> coe du_call'45'tr_1960 (coe v1 v7 v2 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate._._.call-tr
d_call'45'tr_1960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1196) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe T_Hit_1196 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_770 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Tr_1550
d_call'45'tr_1960 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11
  = du_call'45'tr_1960 v8
du_call'45'tr_1960 :: Maybe T_Hit_1196 -> T_Tr_1550
du_call'45'tr_1960 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe seq (coe v1) (coe C_t'45'hit_1768)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_t'45'miss_1776
      _ -> MAlonzo.RTE.mazUnreachableError
